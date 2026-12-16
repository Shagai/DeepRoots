import DeepRoots.Histories

/-!
# An observation that was discarded

The old state of a recipient is independent of the source. A member
has already retained or replaced the source and remains stable until the
final overwrite. We test whether the earlier snapshots genuinely differ.
-/

noncomputable section
namespace DeepRoots
open Story

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem agreement_identity {α : Type} [Fintype α] (p : Law α) (x y : α → Bool) :
    p.expect (fun a => hit (x a) (y a)) =
    (1 + p.expect (fun a => sign (x a) * sign (y a))) / 2 := by
  have id (a b : Bool) : hit a b = (1/2 : ℝ) + (1/2) * (sign a * sign b) := by
    cases a <;> cases b <;> norm_num [hit, sign]
  simp_rw [id]
  rw [Law.expect_add, Law.expect_const, Law.expect_scale]
  ring

theorem sign_selected (r : Rate) (d : Bool) :
    (cellLaw r).expect (fun x => sign (selected d x)) = sign d * r.val := by
  rw [cellLaw, Law.expect_pair]
  cases d <;> simp [Law.expect, fair, coin, selected, sign] <;> ring

theorem sign_early (r : Rate) (d member : Bool) :
    (cellLaw r).expect (fun x => sign (early member d x)) =
      if member then sign d * r.val else 0 := by
  cases member
  · rw [cellLaw, Law.expect_pair]
    simp [early, Law.expect, fair, coin, sign]
  · exact sign_selected r d

/-- The correlation of signs between final position 1 and an earlier state. -/
theorem early_correlation (p : Rates) (g : Group) (i : Site) (hi : 0 ≠ i) :
    (history p g).expect (fun z => sign (z.2 0) * sign (z.1 i)) =
      if g i then (p.copy 0).val * (p.copy i).val else 0 := by
  rw [history, Law.expect_map]
  have hh (x : Bool × Bool) :
      (Law.independent fun j => cellLaw (p.copy j)).expect
        (fun c => sign ((realize g (x, c)).2 0) * sign ((realize g (x, c)).1 i)) =
        if g i then (p.copy 0).val * (p.copy i).val else 0 := by
    have fst (c : Cells) : (realize g (x, c)).2 0 = selected x.1 (c 0) := by
      rw [sameSeed]
      simp [finish]
    simp_rw [fst]
    change (Law.independent fun j => cellLaw (p.copy j)).expect
      (fun c => sign (selected x.1 (c 0)) * sign (early (g i) x.1 (c i))) = _
    rw [Law.expect_two _ 0 i hi (fun c => sign (selected x.1 c))
      (fun c => sign (early (g i) x.1 c)), sign_selected, sign_early]
    cases h : g i <;> cases h' : x.1 <;> simp [sign]
  rw [seeds, Law.expect_pair]
  simp_rw [hh]
  exact Law.expect_const _ _

def earlyAgreement (p : Rates) (g : Group) (i : Site) : ℝ :=
  (history p g).expect (fun z => hit (z.2 0) (z.1 i))

theorem early_formula (p : Rates) (g : Group) (i : Site) (hi : 0 ≠ i) :
    earlyAgreement p g i =
      (1 + if g i then (p.copy 0).val * (p.copy i).val else 0) / 2 := by
  rw [earlyAgreement, agreement_identity (history p g) (fun z => z.2 0) (fun z => z.1 i),
    early_correlation p g i hi]

/-- A member other than position five is unchanged between the two snapshots. -/
theorem stable (g : Group) (s : Seed) (i : Site) (hi : i ≠ 4) (hm : g i = true) :
    (realize g s).2 i = (realize g s).1 i := by
  simp [realize, finish, hi, advance, hm]

theorem late_agreement (p : Rates) (g : Group) (i : Site) (hi : 0 ≠ i) (hj : i ≠ 4) :
    (tips p g).expect (fun y => hit (y 0) (y i)) =
      (1 + (p.copy 0).val * (p.copy i).val) / 2 := by
  rw [tips_eq p g H3.group]
  have eq := early_formula p H3.group i hi
  have hm : H3.group i = true := rfl
  rw [hm, if_pos rfl, earlyAgreement, history, Law.expect_map] at eq
  rw [tips, Law.expect_map, history, Law.expect_map]
  simp_rw [stable H3.group _ i hj hm]
  exact eq

theorem first_two (g : Group) :
    (tips benchmark g).expect (fun y => hit (y 0) (y 1)) = 2/3 := by
  rw [late_agreement benchmark g 1 (by decide) (by decide)]
  norm_num [benchmark]

/-- Add the *bits* at earlier positions 2 and 3, never the membership flags. -/
abbrev Rich := Word × Bool × Bool

def keepEarlier (z : Record) : Rich := (z.2, z.1 1, z.1 2)

def enriched (p : Rates) (g : Group) : Law Rich :=
  (history p g).map keepEarlier

def signature (m : Law Rich) : ℝ × ℝ :=
  (m.expect (fun x => hit (x.1 0) x.2.1), m.expect (fun x => hit (x.1 0) x.2.2))

theorem signature_formula (p : Rates) (g : Group) :
    signature (enriched p g) = (earlyAgreement p g 1, earlyAgreement p g 2) := by
  simp only [signature, enriched, Law.expect_map, keepEarlier, earlyAgreement]

theorem benchmark_signatures (h : Story) :
    signature (enriched benchmark h.group) =
      match h with
      | H1 => (1/2, 1/2)
      | H2 => (2/3, 1/2)
      | H3 => (2/3, 13/20) := by
  rw [signature_formula, early_formula _ _ 1 (by decide), early_formula _ _ 2 (by decide)]
  have p0 : (benchmark.copy 0).val = 1/2 := rfl
  have p1 : (benchmark.copy 1).val = 2/3 := rfl
  have p2 : (benchmark.copy 2).val = 3/5 := rfl
  rw [p0, p1, p2]
  cases h <;> norm_num [Story.group, show (2 : Site) ≠ 0 by decide]

/-- The three underlying histories are genuinely distinct in observable binary
states. Retrieving both earlier bits distinguishes their probability laws. -/
theorem enriched_identifiable :
    Function.Injective (fun h : Story => enriched benchmark h.group) := by
  intro a b h
  have eq := congrArg signature h
  change signature (enriched benchmark a.group) = signature (enriched benchmark b.group) at eq
  rw [benchmark_signatures, benchmark_signatures] at eq
  cases a <;> cases b <;> first | rfl | norm_num at eq

theorem history_identifiable :
    Function.Injective (fun h : Story => history benchmark h.group) := by
  intro a b h
  apply enriched_identifiable
  exact congrArg (fun m : Law Record => m.map keepEarlier) h

/-- Changing membership at an unobserved earlier site leaves even the entire
enriched law unchanged. This statement concerns laws, not just two moments. -/
theorem enriched_eq (p : Rates) (g k : Group) (h₂ : g 1 = k 1) (h₃ : g 2 = k 2) :
    enriched p g = enriched p k := by
  have path (s : Seed) : keepEarlier (realize g s) = keepEarlier (realize k s) := by
    simp only [keepEarlier, sameSeed]
    simp only [realize, h₂, h₃]
  simp only [enriched, history, Law.map_map, path]

/-- A proper source group, positions 1, 2, 3 only. -/
def triple : Group := fun i => decide (i.val < 3)

theorem partial_still_mimics (p : Rates) :
    triple ≠ H3.group ∧ enriched p triple = enriched p H3.group := by
  refine ⟨?_, enriched_eq p triple H3.group rfl rfl⟩
  intro eq
  have bad := congrFun eq 3
  exact Bool.false_ne_true bad

/-- At the benchmark even these two histories disagree on an actual omitted
measurement, position 4 before contact against position 1 at the end. -/
theorem fourth_separates :
    earlyAgreement benchmark triple 3 = 1/2 ∧
    earlyAgreement benchmark H3.group 3 = 11/16 ∧
    history benchmark triple ≠ history benchmark H3.group := by
  have t : earlyAgreement benchmark triple 3 = 1/2 := by
    rw [early_formula _ _ _ (by decide), if_neg (show triple 3 ≠ true by decide)]
    norm_num
  have c : earlyAgreement benchmark H3.group 3 = 11/16 := by
    rw [early_formula _ _ _ (by decide), if_pos (show H3.group 3 = true by rfl),
      show (benchmark.copy 0).val = 1/2 from rfl,
      show (benchmark.copy 3).val = 3/4 from rfl]
    norm_num
  refine ⟨t, c, ?_⟩
  intro eq
  unfold earlyAgreement at t c
  rw [eq] at t
  linarith

end DeepRoots
