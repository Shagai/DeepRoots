import Three.Tensor
import Three.Law
import Mathlib.Tactic.Linarith

/-! Identification is stated for probabilities. The weights in `Three.Tensor`
are indicators of observed values, the constant 1, or the observed sign. -/

noncomputable section
namespace Three

variable {p q : World}

theorem integral (hp : p.Valid) (r f g y z : Test) :
    measure (mass p) r f g y z = tensor p r f g y z := by
  have h : mass p = fun a b c d e ↦
      poly p (sgn a) (sgn b) (sgn c) (sgn d) (sgn e) / 32 := by
    funext a b c d e
    exact mass_poly hp a b c d e
  rw [h, Walsh.integrate]

theorem mass_total (hp : p.Valid) :
    measure (mass p) unitT unitT unitT unitT unitT = 1 := by
  rw [integral hp]
  norm_num [tensor, unitT]

theorem fourth (hp : p.Valid) :
    measure (mass p) signT signT unitT signT signT = p.RaYY := by
  rw [integral hp]
  norm_num [tensor, unitT, signT]

theorem extract (hp : p.Valid) (hq : q.Valid) (e : mass p = mass q) : EqualMoments p q := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have he := congrArg (fun l ↦ measure l signT signT unitT unitT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT unitT signT unitT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT signT signT unitT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT signT unitT signT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT unitT signT unitT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT unitT unitT signT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT unitT unitT unitT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT unitT signT signT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT signT unitT unitT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT unitT unitT signT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT signT signT signT unitT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT signT signT unitT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT signT unitT signT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l signT unitT signT signT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he
  · have he := congrArg (fun l ↦ measure l unitT signT signT signT signT) e
    simpa only [integral hp, integral hq, tensor, unitT, signT, zero_mul, mul_zero, mul_one,
      one_mul, zero_add, add_zero] using he

theorem mass_iff_moments (hp : p.Valid) (hq : q.Valid) :
    mass p = mass q ↔ EqualMoments p q := by
  refine ⟨extract hp hq, fun e ↦ ?_⟩
  funext r f g y z
  rw [mass_poly hp, mass_poly hq]
  unfold poly
  rw [e.ca, e.cb, e.oa, e.ob, e.ba, e.bb, e.k, e.aa, e.ab, e.la, e.lb, e.yy, e.ra, e.rb, e.abyy]

private lemma empty_coord {u : Option Bool} (h : width u = 0) : (select u).2 = 0 := by
  cases u <;> simp_all [select, unitT, width]

theorem pairs_to_triples (hp : p.Valid) (hq : q.Valid) (e : PairEq p q) :
    ThroughThree (mass p) (mass q) := by
  intro r f g y z hw
  have eca : (select r).2 * (select f).2 * (select g).2 * (select y).2 = 0 := by
    have hz : width r = 0 ∨ width f = 0 ∨ width g = 0 ∨ width y = 0 := by omega
    rcases hz with e | e | e | e <;> simp [empty_coord e]
  have ecb : (select r).2 * (select f).2 * (select g).2 * (select z).2 = 0 := by
    have hz : width r = 0 ∨ width f = 0 ∨ width g = 0 ∨ width z = 0 := by omega
    rcases hz with e | e | e | e <;> simp [empty_coord e]
  have era : (select r).2 * (select f).2 * (select y).2 * (select z).2 = 0 := by
    have hz : width r = 0 ∨ width f = 0 ∨ width y = 0 ∨ width z = 0 := by omega
    rcases hz with e | e | e | e <;> simp [empty_coord e]
  have erb : (select r).2 * (select g).2 * (select y).2 * (select z).2 = 0 := by
    have hz : width r = 0 ∨ width g = 0 ∨ width y = 0 ∨ width z = 0 := by omega
    rcases hz with e | e | e | e <;> simp [empty_coord e]
  have eabyy : (select f).2 * (select g).2 * (select y).2 * (select z).2 = 0 := by
    have hz : width f = 0 ∨ width g = 0 ∨ width y = 0 ∨ width z = 0 := by omega
    rcases hz with e | e | e | e <;> simp [empty_coord e]
  unfold marginal
  rw [integral hp, integral hq]
  unfold tensor
  rw [e.oa, e.ob, e.ba, e.bb, e.k, e.aa, e.ab, e.la, e.lb, e.yy, eca, ecb, era, erb, eabyy]
  simp

def ThroughTwo (m n : Law) : Prop :=
  ∀ r f g y z : Option Bool, width r + width f + width g + width y + width z ≤ 2 →
    marginal m r f g y z = marginal n r f g y z

theorem restrict_pairs {m n : Law} (e : ThroughThree m n) : ThroughTwo m n :=
  fun _ _ _ _ _ hw ↦ e _ _ _ _ _ (by omega)

theorem two_iff_pairs (hp : p.Valid) (hq : q.Valid) :
    ThroughTwo (mass p) (mass q) ↔ PairEq p q := by
  refine ⟨fun e ↦ ?_, fun h ↦ restrict_pairs (pairs_to_triples hp hq h)⟩
  constructor
  · have h := e (some true) (some true) none none none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e (some true) none (some true) none none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none (some true) (some true) none none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none (some true) none (some true) none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none none (some true) none (some true) (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e (some true) none none (some true) none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e (some true) none none none (some true) (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none none (some true) (some true) none (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none (some true) none none (some true) (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith
  · have h := e none none none (some true) (some true) (by decide)
    unfold marginal at h
    rw [integral hp, integral hq] at h
    norm_num [select, unitT, sgn, tensor] at h
    linarith

theorem triples_iff_pairs (hp : p.Valid) (hq : q.Valid) :
    ThroughThree (mass p) (mass q) ↔ PairEq p q :=
  ⟨fun e ↦ (two_iff_pairs hp hq).mp (restrict_pairs e), pairs_to_triples hp hq⟩

end Three
