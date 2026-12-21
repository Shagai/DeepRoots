import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-prior testing for known finite laws

The optimal risk is half the overlap. The affinity tensorizes and gives
bounds above and below the testing error. All arguments use finite sums.
-/

noncomputable section
namespace Three.Testing

variable {X : Type} [Fintype X] {p q : X → ℝ}

structure Probability (p : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def trials (p : X → ℝ) (n : ℕ) (w : Fin n → X) : ℝ := ∏ j, p (w j)
def affinity (p q : X → ℝ) : ℝ := ∑ i, Real.sqrt (p i * q i)
def risk (p q : X → ℝ) : ℝ := (∑ i, min (p i) (q i)) / 2
def loss (p q test : X → ℝ) : ℝ :=
  (∑ i, (p i * test i + q i * (1 - test i))) / 2

/-- A test gives the probability of choosing q at each observation. -/
theorem optimal (p q : X → ℝ) :
    (∀ test : X → ℝ, (∀ i, 0 ≤ test i ∧ test i ≤ 1) → risk p q ≤ loss p q test) ∧
    (∃ test : X → ℝ, (∀ i, 0 ≤ test i ∧ test i ≤ 1) ∧ risk p q = loss p q test) := by
  constructor
  · intro test ht
    unfold risk loss
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    have a := mul_le_mul_of_nonneg_right (min_le_left (p i) (q i)) (ht i).1
    have b := mul_le_mul_of_nonneg_right (min_le_right (p i) (q i)) (sub_nonneg.mpr (ht i).2)
    linarith
  · refine ⟨fun i ↦ if p i ≤ q i then 1 else 0, fun i ↦ ?_, ?_⟩
    · dsimp only
      split <;> norm_num
    · unfold risk loss
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      split
      · next h => simp [min_eq_left h]
      · next h => simp [min_eq_right (le_of_not_ge h)]

lemma repeat_prob (hp : Probability p) (n : ℕ) : Probability (trials p n) := by
  constructor
  · exact fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ hp.nn _)
  · unfold trials
    rw [← Fintype.sum_pow, hp.total, one_pow]

lemma repeat_affinity (hp : Probability p) (hq : Probability q) (n : ℕ) :
    affinity (trials p n) (trials q n) = affinity p q ^ n := by
  unfold affinity trials
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ (fun _ _ ↦ mul_nonneg (hp.nn _) (hq.nn _))

lemma affinity_bounds (hp : Probability p) (hq : Probability q) :
    0 ≤ affinity p q ∧ affinity p q ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · have h : affinity p q ^ 2 ≤ (∑ i, p i) * ∑ i, q i := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      · exact fun _ _ ↦ hp.nn _
      · exact fun _ _ ↦ hq.nn _
      · exact fun _ _ ↦ Real.sq_sqrt (mul_nonneg (hp.nn _) (hq.nn _))
    rw [hp.total, hq.total] at h
    nlinarith

theorem upper (hp : Probability p) (hq : Probability q) : 2 * risk p q ≤ affinity p q := by
  rw [risk, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Finset.sum_le_sum
  intro i _
  have h : min (p i) (q i) ^ 2 ≤ p i * q i := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp.nn i) (hq.nn i)) (hp.nn i)
  nlinarith [Real.sqrt_nonneg (p i * q i), Real.sq_sqrt (mul_nonneg (hp.nn i) (hq.nn i))]

theorem lower (hp : Probability p) (hq : Probability q) :
    (1 - 2 * risk p q) ^ 2 ≤ 1 - affinity p q ^ 2 := by
  have h : affinity p q ^ 2 ≤ (∑ i, min (p i) (q i)) * ∑ i, max (p i) (q i) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun _ _ ↦ le_min (hp.nn _) (hq.nn _)
    · exact fun _ _ ↦ (hp.nn _).trans (le_max_left _ _)
    · intro i _
      rw [Real.sq_sqrt (mul_nonneg (hp.nn i) (hq.nn i))]
      rcases le_total (p i) (q i) with e|e
      · rw [min_eq_left e, max_eq_right e]
      · rw [min_eq_right e, max_eq_left e, mul_comm]
  have he : (∑ i, min (p i) (q i)) + (∑ i, max (p i) (q i)) = 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [min_add_max]
    rw [Finset.sum_add_distrib, hp.total, hq.total]
    norm_num
  rw [show (∑ i, max (p i) (q i)) = 2 - ∑ i, min (p i) (q i) by linarith] at h
  unfold risk
  linarith

lemma linear (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (n : ℕ) :
    1 - a ^ n ≤ n * (1 - a) ∧ (1 + n * (1 - a)) * a ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    constructor
    · nlinarith [ih.1, mul_nonneg (sub_nonneg.mpr (show a ^ n ≤ 1 from pow_le_one₀ ha hb)) (sub_nonneg.mpr hb)]
    · have ht : (1 + (n + 1 : ℝ) * (1 - a)) * a ≤ 1 + n * (1 - a) := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sq_nonneg (1 - a)),
          sq_nonneg (1 - a)]
      rw [← mul_assoc, mul_comm _ (a ^ n), mul_assoc, mul_comm (a ^ n)]
      nlinarith [ih.2, mul_le_mul_of_nonneg_right ht (pow_nonneg ha n)]

/-- Nonasymptotic bounds in units of n times one minus the affinity. -/
theorem sandwich (hp : Probability p) (hq : Probability q) (n : ℕ) :
    (1 - 2 * risk (trials p n) (trials q n)) ^ 2 ≤ 2 * n * (1 - affinity p q) ∧
    2 * risk (trials p n) (trials q n) * (1 + n * (1 - affinity p q)) ≤ 1 := by
  obtain ⟨ha, hb⟩ := affinity_bounds hp hq
  obtain ⟨s, t⟩ := linear _ ha hb n
  have a := upper (repeat_prob hp n) (repeat_prob hq n)
  have b := lower (repeat_prob hp n) (repeat_prob hq n)
  rw [repeat_affinity hp hq] at a b
  refine ⟨by nlinarith [sq_nonneg (1 - affinity p q ^ n)], ?_⟩
  have hn : 0 ≤ 1 + n * (1 - affinity p q) :=
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hb))
  linarith [mul_le_mul_of_nonneg_right a hn]

end Three.Testing
