import Three.Distance
import Three.Floor

/-!
# What attenuation costs in independent draws

For any specified error target strictly between zero and one half, the
minimum number of observations is bounded above and below by constants
times the inverse square of the product of the two attenuation factors.
The upper bound includes integer rounding. No continuous approximation
or asymptotic normality is assumed.
-/

noncomputable section
namespace Three.Weak
open Testing
variable {s t : ℝ}

private lemma cell_bound {a b : ℝ} (ha : 1/512 ≤ a) (hb : 1/512 ≤ b) :
    a + b - 2 * Real.sqrt (a * b) ≤ 128 * (b - a) ^ 2 := by
  have h0 := mul_le_mul ha hb (by norm_num) (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ a * b by linarith)
  have hr : 1/512 ≤ Real.sqrt (a * b) := by
    nlinarith [Real.sqrt_nonneg (a * b)]
  have sum : 1/128 ≤ a + b + 2 * Real.sqrt (a * b) := by linarith
  have diff : 0 ≤ a + b - 2 * Real.sqrt (a * b) := by
    by_contra! he
    nlinarith [mul_pos (show 0 < a + b + 2 * Real.sqrt (a*b) by linarith)
      (show 0 < 2 * Real.sqrt (a*b) - (a + b) by linarith), sq_nonneg (b - a)]
  have prod := mul_le_mul_of_nonneg_left sum diff
  nlinarith

theorem upper (h : Usable s t) :
    1 - affinity (prob (P s t)) (prob (Q s t)) ≤ 13 / 4 * signal s t ^ 2 := by
  have e := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ ↦ cell_bound (floorP h w) (floorQ h w))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (probability (validP h)).total, (probability (validQ h)).total, squared h] at e
  unfold affinity
  linarith

def error (s t : ℝ) (n : ℕ) : ℝ :=
  risk (trials (prob (P s t)) n) (trials (prob (Q s t)) n)

theorem bounds (h : Usable s t) (n : ℕ) :
    (1 - 2 * error s t n) ^ 2 ≤ 13 / 2 * n * signal s t ^ 2 ∧
    2 * error s t n * (1 + n * signal s t ^ 2 / 8) ≤ 1 := by
  have a := probability (validP h)
  have b := probability (validQ h)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨u, v⟩ := sandwich a b n
  have nn : 0 ≤ error s t n :=
    div_nonneg (Finset.sum_nonneg fun w _ ↦
      le_min ((repeat_prob a n).nn w) ((repeat_prob b n).nn w)) (by norm_num)
  unfold error at *
  constructor
  · linarith [mul_le_mul_of_nonneg_left (upper h) hn]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lower h) hn) nn]

/-- The two implications bracket the sample size, including arbitrary
unequal attenuation factors, for every finite number of i.i.d. draws. -/
theorem resources (h : Usable s t) (n : ℕ) {α : ℝ} (hb : α < 1/2) :
    (error s t n ≤ α → (1 - 2 * α) ^ 2 ≤ 13 / 2 * n * (3 / 2816 * s * t) ^ 2) ∧
    (1 ≤ 2 * α * (1 + n * (3 / 2816 * s * t) ^ 2 / 8) → error s t n ≤ α) := by
  obtain ⟨hn, hs⟩ := bounds h n
  unfold signal at hn hs
  constructor
  · intro e
    have de : 0 ≤ 1 - α - error s t n := by linarith
    have d := mul_nonneg (sub_nonneg.mpr e) de
    exact le_trans (by nlinarith : (1 - 2 * α) ^ 2 ≤ (1 - 2 * error s t n) ^ 2) hn
  · intro e
    have k : 0 < 1 + (n : ℝ) * (3 / 2816 * s * t) ^ 2 / 8 := by positivity
    have he := le_of_mul_le_mul_right (hs.trans e) k
    linarith

/-- Even the best binary decision on a fixed number of independent draws
can be forced above any proposed error threshold below one half. Both
sites retain positive early weight, and each law still identifies its rates. -/
theorem no_uniform_budget (n : ℕ) {α : ℝ} (ha : 0 < α) (hb : α < 1/2) :
    ∃ s : ℝ, Usable s s ∧ Criterion (P s s) ∧ Criterion (Q s s) ∧
      (P s s).x ≠ (Q s s).x ∧ α < error s s n := by
  let d := 1 - 2*α
  have hd : 0 < d := by unfold d; linarith
  have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  let s := d / (n + 1 : ℝ)
  have h0 : 0 < s := by unfold s; positivity
  have h1 : s ≤ 1 := by
    unfold s d
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h : Usable s s := ⟨h0, h1, h0, h1⟩
  obtain ⟨e, f, g, _⟩ := coincide h
  refine ⟨s, h, e, f, g, ?_⟩
  by_contra! he
  have hk := (resources h n hb).1 he
  have heq : d = (n + 1 : ℝ) * s := by
    unfold s
    rw [mul_div_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)]
  change d ^ 2 ≤ _ at hk
  rw [heq, mul_pow] at hk
  have hh : (s ^ 2) ^ 2 ≤ s ^ 2 := by
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsq)]
  have hs : 13/2 * (n : ℝ) * (3/2816 * s * s) ^ 2 ≤ n * s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hh nn, mul_nonneg nn (sq_nonneg s)]
  have hl : (n : ℝ) < (n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  exact (mul_lt_mul_of_pos_right hl (pow_pos h0 2)).not_ge (hk.trans hs)

end Three.Weak
