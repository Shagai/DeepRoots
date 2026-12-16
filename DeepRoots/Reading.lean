import DeepRoots.Dependence

/-!
# A common observation channel for uncertain dates and reading errors

This model describes an earlier measurement by its probability of
preceding contact and the chance of flipping the read bit. The timing and
error flags are independent and are freshly drawn for each measured site.
-/

noncomputable section
namespace DeepRoots
open Story

/-- A date flag and an error flag. -/
def instrument (u e : Rate) : Law (Bool × Bool) := (coin u).pair (coin e)

def readBit (flags : Bool × Bool) (old now : Bool) : Bool :=
  let raw := if flags.1 then old else now
  if flags.2 then !raw else raw

def readLaw (m : Law Rich) (u e : Rate) : Law Rich :=
  let q := instrument u e
  (m.pair (q.pair q)).map (fun z =>
    (z.1.1, readBit z.2.1 z.1.2.1 (z.1.1 1), readBit z.2.2 z.1.2.2 (z.1.1 2)))

def adjusted (u e : Rate) (a b : ℝ) : ℝ :=
  e.val + (1 - 2 * e.val) * (u.val * a + (1 - u.val) * b)

theorem read_one (a b c : Bool) (u e : Rate) :
    (instrument u e).expect (fun d => hit a (readBit d b c)) =
      adjusted u e (hit a b) (hit a c) := by
  rw [instrument, Law.expect_pair]
  cases a <;> cases b <;> cases c <;>
    simp [Law.expect, coin, hit, readBit, adjusted] <;> ring

theorem average_reading (m : Law Rich) (ref old now : Rich → Bool) (u e : Rate) :
    m.expect (fun x => (instrument u e).expect
      (fun d => hit (ref x) (readBit d (old x) (now x)))) =
    adjusted u e (m.expect fun x => hit (ref x) (old x))
      (m.expect fun x => hit (ref x) (now x)) := by
  simp_rw [read_one]
  unfold adjusted
  rw [Law.expect_add, Law.expect_const, Law.expect_scale, Law.expect_add,
    Law.expect_scale, Law.expect_scale]

def currentAgreement (m : Law Word) (i : Site) : ℝ :=
  m.expect (fun y => hit (y 0) (y i))

theorem read_signature (p : Rates) (g : Group) (u e : Rate) :
    signature (readLaw (enriched p g) u e) =
      (adjusted u e (earlyAgreement p g 1) (currentAgreement (tips p g) 1),
       adjusted u e (earlyAgreement p g 2) (currentAgreement (tips p g) 2)) := by
  simp only [signature, readLaw, Law.expect_map, Law.expect_pair, Law.expect_const]
  rw [average_reading _ (fun x => x.1 0) (fun x => x.2.1) (fun x => x.1 1),
      average_reading _ (fun x => x.1 0) (fun x => x.2.2) (fun x => x.1 2)]
  simp only [enriched, Law.expect_map, keepEarlier, tips, earlyAgreement, currentAgreement]

def readings (u e : Rate) (h : Story) : Law Rich :=
  readLaw (enriched benchmark h.group) u e

theorem signatures (u e : Rate) (h : Story) :
    signature (readings u e h) =
      match h with
      | H1 => (adjusted u e (1/2) (2/3), adjusted u e (1/2) (13/20))
      | H2 => (adjusted u e (2/3) (2/3), adjusted u e (1/2) (13/20))
      | H3 => (adjusted u e (2/3) (2/3), adjusted u e (13/20) (13/20)) := by
  have earlier := benchmark_signatures h
  rw [signature_formula] at earlier
  have later : currentAgreement (tips benchmark h.group) 2 = 13/20 := by
    rw [currentAgreement, late_agreement _ _ _ (by decide) (by decide),
      show (benchmark.copy 0).val = 1/2 from rfl,
      show (benchmark.copy 2).val = 3/5 from rfl]
    norm_num
  rw [readings, read_signature, later, show currentAgreement (tips benchmark h.group) 1 = 2/3
    from first_two _]
  cases h <;> simp only [Prod.mk.injEq] at earlier <;> rw [earlier.1, earlier.2]

/-- At fixed, known measurement quality this is an exact criterion for the two
agreement probabilities to distinguish the three selected histories. -/
theorem signature_criterion (u e : Rate) :
    Function.Injective (fun h => signature (readings u e h)) ↔
      u.val ≠ 0 ∧ e.val ≠ 1/2 := by
  constructor
  · intro inj
    have sep : signature (readings u e H1) ≠ signature (readings u e H2) :=
      fun eq => (by decide : H1 ≠ H2) (inj eq)
    rw [signatures, signatures] at sep
    constructor
    · intro hu
      apply sep
      simp [adjusted, hu]
    · intro he
      apply sep
      norm_num [adjusted, he]
  · rintro ⟨hu, he⟩ a b eq
    have h : u.val * (1 - 2 * e.val) ≠ 0 :=
      mul_ne_zero hu (by intro h; apply he; linarith)
    have s₂ : adjusted u e (1/2) (2/3) ≠ adjusted u e (2/3) (2/3) := by
      intro equal
      unfold adjusted at equal
      apply h
      linarith
    have s₃ : adjusted u e (1/2) (13/20) ≠ adjusted u e (13/20) (13/20) := by
      intro equal
      unfold adjusted at equal
      apply h
      linarith
    change signature (readings u e a) = signature (readings u e b) at eq
    rw [signatures, signatures] at eq
    cases a <;> cases b <;> first
      | rfl
      | exact (s₂ (congrArg Prod.fst eq)).elim
      | exact (s₂ (congrArg Prod.fst eq.symm)).elim
      | exact (s₃ (congrArg Prod.snd eq)).elim
      | exact (s₃ (congrArg Prod.snd eq.symm)).elim

theorem readings_identifiable (u e : Rate) (hu : u.val ≠ 0) (he : e.val ≠ 1/2) :
    Function.Injective (readings u e) := by
  intro a b eq
  exact (signature_criterion u e).mpr ⟨hu, he⟩ (congrArg signature eq)

/-- When there is no timing information or the error flag is fair,
even the conditional law of a single reading loses its old input. -/
theorem erase_old (u e : Rate) (lost : u.val = 0 ∨ e.val = 1/2) (old now : Bool)
    (f : Bool → ℝ) :
    (instrument u e).expect (fun d => f (readBit d old now)) =
    (instrument u e).expect (fun d => f (readBit d now now)) := by
  rw [instrument, Law.expect_pair, Law.expect_pair]
  rcases lost with h | h <;> cases old <;> cases now <;>
    simp [Law.expect, coin, readBit, h] <;> left <;> ring

def discardOld (x : Rich) : Rich := (x.1, x.1 1, x.1 2)

theorem erase_both (u e : Rate) (lost : u.val = 0 ∨ e.val = 1/2) (m : Law Rich) :
    readLaw m u e = readLaw (m.map discardOld) u e := by
  let q := instrument u e
  have mass {α : Type} [Fintype α] (p : Law α) (f : α → Rich) (z : Rich) :
      (p.map f).mass z = p.expect (fun a => hit (f a) z) := rfl
  ext y
  simp only [readLaw, mass]
  rw [Law.expect_pair m, Law.expect_pair (m.map discardOld), Law.expect_map]
  apply congrArg m.expect
  funext x
  rw [Law.expect_pair, Law.expect_pair]
  let test (a b : Bool) : ℝ := hit (x.1, a, b) y
  calc
    _ = q.expect (fun d => q.expect (fun b =>
        test (readBit d (x.1 1) (x.1 1)) (readBit b x.2.2 (x.1 2)))) :=
      erase_old u e lost x.2.1 (x.1 1)
        (fun a => q.expect fun b => test a (readBit b x.2.2 (x.1 2)))
    _ = _ := by
      apply congrArg q.expect
      funext a
      exact erase_old u e lost x.2.2 (x.1 2) (test (readBit a (x.1 1) (x.1 1)))

/-- Failure of the signatures alone would be insufficient to conclude equality
of laws. Here both observed old inputs can actually be erased. -/
theorem readings_collapse (u e : Rate) (lost : u.val = 0 ∨ e.val = 1/2)
    (a b : Story) : readings u e a = readings u e b := by
  have collapse (h : Story) :
      (enriched benchmark h.group).map discardOld =
      (tips benchmark h.group).map (fun y => (y, y 1, y 2)) := by
    rw [enriched, tips, Law.map_map, Law.map_map]
    rfl
  unfold readings
  rw [erase_both u e lost (enriched _ a.group), erase_both u e lost (enriched _ b.group),
    collapse, collapse, tips_eq benchmark a.group b.group]

theorem reading_criterion (u e : Rate) :
    Function.Injective (readings u e) ↔ u.val ≠ 0 ∧ e.val ≠ 1/2 := by
  constructor
  · intro inj
    have sep : readings u e H1 ≠ readings u e H2 :=
      fun eq => (by decide : H1 ≠ H2) (inj eq)
    exact ⟨fun h => sep (readings_collapse u e (.inl h) H1 H2),
      fun h => sep (readings_collapse u e (.inr h) H1 H2)⟩
  · rintro ⟨hu, he⟩
    exact readings_identifiable u e hu he

/-- This agreement uses position 2 itself as reference, rather than position 1. -/
def sameSite (m : Law Rich) : ℝ := m.expect fun x => hit (x.1 1) x.2.1

theorem sameSite_formula (u e : Rate) (h : Story) :
    sameSite (readings u e h) =
      adjusted u e (if h.group 1 then 1 else 2/3) 1 := by
  simp only [sameSite, readings, readLaw, Law.expect_map, Law.expect_pair, Law.expect_const]
  rw [average_reading _ (fun x => x.1 1) (fun x => x.2.1) (fun x => x.1 1)]
  have ident (b : Bool) : hit b b = 1 := if_pos rfl
  simp only [ident, Law.expect_const]
  suffices e₂ : (enriched benchmark h.group).expect (fun x => hit (x.1 1) x.2.1) =
      (if h.group 1 then 1 else 2/3) by rw [e₂]
  let f (d : Bool) (c : Cell) := hit (selected d c) (early (h.group 1) d c)
  have calcOne (d : Bool) :
      (cellLaw (benchmark.copy 1)).expect (f d) = (if h.group 1 then 1 else 2/3) := by
    rw [cellLaw, Law.expect_pair]
    have rc : (benchmark.copy 1).val = 2/3 := rfl
    cases d <;> cases hm : h.group 1 <;>
      norm_num [Law.expect, f, fair, coin, rc, early, selected, hm, hit, Fintype.sum_bool]
  have path (s : Seed) :
      hit ((realize h.group s).2 1) ((realize h.group s).1 1) = f s.1.1 (s.2 1) := by
    rw [sameSeed]
    simp [finish, show (1 : Site) ≠ 4 by decide, f, realize]
  rw [enriched, Law.expect_map, history, Law.expect_map]
  simp only [keepEarlier, path]
  rw [seeds, Law.expect_pair]
  simp_rw [Law.expect_one _ 1 (f _), calcOne]
  exact Law.expect_const _ _

/-- The fixed-quality criterion cannot be used across instruments.
Here the two summaries coincide but the full observations distinguish the laws. -/
theorem unequal_quality :
    let a := readings ⟨1/2, by norm_num⟩ ⟨0, by norm_num⟩ H1
    let b := readings ⟨1, by norm_num⟩ ⟨1/4, by norm_num⟩ H3
    signature a = (7/12, 23/40) ∧ signature b = signature a ∧
    sameSite a = 5/6 ∧ sameSite b = 3/4 ∧ a ≠ b := by
  intro a b
  have x : sameSite a = 5/6 := by
    unfold a
    rw [sameSite_formula]
    norm_num [adjusted, Story.group]
  have y : sameSite b = 3/4 := by
    unfold b
    rw [sameSite_formula]
    norm_num [adjusted, Story.group]
  refine ⟨?_, ?_, x, y, ?_⟩
  · unfold a
    rw [signatures]
    norm_num [adjusted]
  · unfold a b
    rw [signatures, signatures]
    norm_num [adjusted]
  · intro eq
    rw [eq] at x
    linarith

end DeepRoots
