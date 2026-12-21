import Three.Attenuation

/-! Exact variation and quadratic distance for the two selected families. -/

noncomputable section
namespace Three.Weak
open Testing
variable {s t : ℝ}

def signal (s t : ℝ) : ℝ := 3 / 2816 * s * t

theorem squared (h : Usable s t) :
    (∑ w, (prob (Q s t) w - prob (P s t) w) ^ 2) = 13 / 256 * signal s t ^ 2 := by
  simp only [Cell, Fintype.sum_prod_type, Fintype.sum_bool, difference h]
  norm_num [sgn, signal]
  ring

lemma variation (h : Usable s t) :
    (∑ w, |prob (Q s t) w - prob (P s t) w|) = signal s t := by
  simp only [Cell, Fintype.sum_prod_type, Fintype.sum_bool, difference h]
  simp only [abs_mul, abs_of_pos h.s0, abs_of_pos h.t0]
  norm_num [sgn, signal]
  ring

lemma overlap {X : Type} [Fintype X] {p q : X → ℝ} (hp : Probability p) (hq : Probability q) :
    2 * risk p q = 1 - (∑ i, |q i - p i|) / 2 := by
  have h (i : X) : |q i - p i| = q i + p i - 2 * min (p i) (q i) := by
    rcases le_total (p i) (q i) with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e), min_eq_left e]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr e), min_eq_right e]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.total, hq.total, risk]
  ring

theorem one_draw (h : Usable s t) :
    risk (prob (P s t)) (prob (Q s t)) = 1/2 - signal s t / 4 := by
  have e := overlap (probability (validP h)) (probability (validQ h))
  rw [variation h] at e
  linarith

theorem lower (h : Usable s t) :
    signal s t ^ 2 / 8 ≤ 1 - affinity (prob (P s t)) (prob (Q s t)) := by
  have e := Testing.lower (probability (validP h)) (probability (validQ h))
  rw [one_draw h] at e
  nlinarith [sq_nonneg (1 - affinity (prob (P s t)) (prob (Q s t)))]

end Three.Weak
