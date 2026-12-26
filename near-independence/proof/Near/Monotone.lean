import Near.Root
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform secant bound for the matching equation

At fixed `p`, the correction in `F` is the product of an increasing
weight and a decreasing factor `Z`. A bound on the decrease in `h`
controls the latter. The resulting estimate gives uniqueness on
the search interval and will also give continuity of the solution.
-/

noncomputable section
namespace Near.Construction

open Set

variable {p B C : ℝ}

private theorem N_diff (p B C : ℝ) :
    N p C - N p B = 405/301 * (C-B) := by
  unfold N J g T
  ring

/-- The slope bound follows by differencing two fractions at fixed `p`. -/
private theorem h_drop (hp : 0 < p) (c0 : 4/5 ≤ C)
    (u : Bounds p B) (v : Bounds p C) (lt : B < C) :
    0 < h p B - h p C ∧ h p B - h p C < (C-B)/5 := by
  have n : 3/2 < N p C := by unfold N J g T; linarith only [c0, hp]
  have lower : 0 < 405/301 * h p B - 6/7 := by
    have hz := u.z0
    unfold Z at hz
    linarith only [hz]
  have upper : 405/301 * h p B - 6/7 < N p C / 5 := by
    have hz := u.z1
    unfold Z at hz
    linarith only [hz, n]
  have identity :
      (h p B - h p C) * N p C = (405/301 * h p B - 6/7) * (C-B) := by
    have left : h p B * N p B = T p B := div_mul_cancel₀ _ u.npos.ne'
    have right : h p C * N p C = T p C := div_mul_cancel₀ _ v.npos.ne'
    have delta : T p C - T p B = 6/7 * (C-B) := by unfold T; ring
    linarith only [left, right, delta, congrArg (h p B * ·) (N_diff p B C)]
  constructor
  · apply (mul_lt_mul_iff_of_pos_right v.npos).mp
    rw [zero_mul, identity]
    exact mul_pos lower (sub_pos.mpr lt)
  · apply (mul_lt_mul_iff_of_pos_right v.npos).mp
    rw [identity]
    linarith only [mul_lt_mul_of_pos_right upper (sub_pos.mpr lt)]

private theorem k_drop (hp : 0 < p) (b1 : B ≤ 9/10)
    (u : Bounds p B) (lt : B < C) : k p C < k p B := by
  have gpos : 0 < g B := by unfold g; linarith only [b1]
  have gc : g C < g B := by unfold g; linarith only [lt]
  unfold k
  apply div_lt_div₀ _ _ _ u.npos
  · linarith only [mul_lt_mul_of_pos_right gc hp]
  · linarith only [N_diff p B C, lt]
  · linarith only [mul_pos gpos hp]

private def weight (p B : ℝ) := s p B / (1 + s p B) * k p B

private theorem weight_pos (u : Bounds p B) : 0 < weight p B :=
  mul_pos (div_pos u.spos (add_pos one_pos u.spos)) u.kpos

private theorem weight_small (hp : 0 < p) (b1 : B ≤ 9/10)
    (u : Bounds p B) : weight p B < 1/3 := by
  have cancel : s p B * (k p B * X p B - B) = B - 480/7 * p :=
    div_mul_cancel₀ _ u.denom.ne'
  have bound : weight p B * X p B < B := by
    unfold weight
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (add_pos one_pos u.spos)]
    linarith only [cancel, hp]
  linarith only [bound, b1, mul_lt_mul_of_pos_left u.x0 (weight_pos u)]

private theorem weight_eq (u : Bounds p B) :
    weight p B * (X p B - 480/7*p / k p B) = B - 480/7*p := by
  have cancel : s p B * (k p B * X p B - B) = B - 480/7 * p :=
    div_mul_cancel₀ _ u.denom.ne'
  have hk := u.kpos.ne'
  have hs := (add_pos one_pos u.spos).ne'
  unfold weight
  field_simp
  linarith only [cancel]

/-- In the identity for the weight, the right side increases while the
positive factor multiplying the weight decreases. -/
private theorem weight_rise (hp : 0 < p) (hp' : p ≤ 1/100) (c0 : 4/5 ≤ C)
    (u : Bounds p B) (v : Bounds p C) (lt : B < C)
    (hdec : 0 < h p B - h p C) (kdec : k p C < k p B) :
    weight p B < weight p C := by
  have pos : 0 < X p C - 480/7*p / k p C := by
    apply lt_of_mul_lt_mul_left _ (weight_pos v).le
    rw [mul_zero, weight_eq v]
    linarith only [c0, hp']
  have dec : X p C - 480/7*p / k p C < X p B - 480/7*p / k p B := by
    have z : 0 < 480/7*p := by linarith only [hp]
    unfold X
    linarith only [hdec, div_lt_div_of_pos_left z v.kpos kdec]
  apply (mul_lt_mul_iff_of_pos_right pos).mp
  refine (mul_lt_mul_of_pos_left dec (weight_pos u)).trans ?_
  rw [weight_eq u, weight_eq v]
  exact sub_lt_sub_right lt _

/-- A uniform decrease estimate on the full search interval. -/
theorem residual_drop (hp : 0 < p) (hp' : p ≤ 1/100)
    (hb : B ∈ Icc (4/5) (9/10)) (hc : C ∈ Icc (4/5) (9/10)) (lt : B < C) :
    4/5 * (C-B) < F p B - F p C := by
  have u := rectangle hp hp' hb
  have v := rectangle hp hp' hc
  have hd := h_drop hp hc.1 u v lt
  have inc := weight_rise hp hp' hc.1 u v lt hd.1 (k_drop hp hb.2 u lt)
  have zd : Z p B - Z p C < 18/35 * (C-B) := by
    unfold Z
    linarith only [hd.2]
  have prod := mul_lt_mul_of_pos (weight_small hp hb.2 u) zd
    (weight_pos u) (by linarith only [lt])
  have gain := mul_lt_mul_of_pos_right inc (show 0 < Z p C by linarith only [v.z0])
  change 4/5 * (C-B) <
    p + 43/49 - B - weight p B * Z p B - (p + 43/49 - C - weight p C * Z p C)
  linarith only [lt, prod, gain]

/-- Error in the residual bounds distance to any solution. -/
theorem root_distance (e : Root p B) (hc : C ∈ Icc (4/5) (9/10)) :
    |B-C| ≤ 5/4 * |F p C| := by
  have hb : B ∈ Icc (4/5) (9/10) := ⟨e.b0, e.b1⟩
  rcases lt_trichotomy B C with lt | eq | gt
  · rw [abs_of_neg (sub_neg.mpr lt)]
    linarith only [residual_drop e.p0 e.p1 hb hc lt, e.zero, neg_le_abs (F p C)]
  · rw [eq, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  · rw [abs_of_pos (sub_pos.mpr gt)]
    linarith only [residual_drop e.p0 e.p1 hc hb gt, e.zero, le_abs_self (F p C)]

/-- Uniqueness concerns the matching equation within this rectangle. -/
theorem root_unique (e : Root p B) (f : Root p C) : B = C := by
  have bound := root_distance (C := C) e ⟨f.b0, f.b1⟩
  rw [f.zero, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at bound
  exact bound

end Near.Construction
