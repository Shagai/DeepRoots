import Paired

/-!
# Reference-rate diameter from comparable retentions

Both models give the same measured moments. At each site the smaller
retention is at least a fraction `a` of the larger one. The proof uses this
comparison directly, leaving its derivation from reading assumptions separate.
-/

noncomputable section

namespace Paired.Stability

/-- Product of the two observed complements, common to both models. -/
def size (m : Model) := (1 - m.a.B m.x) * (1 - m.b.B m.x)

private lemma weight_pos {i : Site} {x : ℝ} (hi : i.Bounds) (hx : x < 1) :
    0 < 1 - i.B x - i.s := by
  rw [Site.weight]
  exact mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hi.t1)) hi.r0

private lemma product_pos {m : Model} (hm : m.Bounds) : 0 < m.W :=
  mul_pos (weight_pos hm.a hm.x1) (weight_pos hm.b hm.x1)

private lemma covariance_pos {m : Model} (hm : m.Bounds) : 0 < m.C := by
  have hx : m.x ^ 2 < 1 := by
    rw [sq]
    exact (mul_lt_of_lt_one_right hm.x0 hm.x1).trans hm.x1
  exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hx)
    (sub_pos.mpr hm.a.t1)) (sub_pos.mpr hm.b.t1)) hm.a.r0) hm.b.r0

/-- Lower bounds on both retentions give an upper bound on the product change. -/
private lemma weight_gap {m n : Model} {a : ℝ} (hm : m.Bounds) (hn : n.Bounds)
    (ba : m.a.B m.x = n.a.B n.x) (bb : m.b.B m.x = n.b.B n.x)
    (ha : 0 ≤ a) (hb : a ≤ 1) (sa : a * m.a.s ≤ n.a.s) (sb : a * m.b.s ≤ n.b.s) :
    n.W - m.W ≤ (1 - a) * size m := by
  have bound : n.W ≤ (1 - m.a.B m.x - a * m.a.s) * (1 - m.b.B m.x - a * m.b.s) := by
    rw [ba, bb]
    exact mul_le_mul (sub_le_sub_left sa _) (sub_le_sub_left sb _)
      (weight_pos hn.b hn.x1).le ((weight_pos hn.a hn.x1).le.trans (sub_le_sub_left sa _))
  calc
    n.W - m.W ≤ (1 - m.a.B m.x - a * m.a.s) * (1 - m.b.B m.x - a * m.b.s) - m.W :=
      sub_le_sub bound le_rfl
    _ = (1 - a) * size m - (1 - a) * (m.W + a * m.a.s * m.b.s) := by
      unfold size Model.W
      ring
    _ ≤ (1 - a) * size m :=
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (product_pos hm).le
        (mul_nonneg (mul_nonneg ha (Site.s_pos hm.a).le) (Site.s_pos hm.b).le)))

/-- Clear the positive denominators. The remainder has two nonnegative terms,
even when the signed change in the weight product is negative. -/
private lemma reference_gap {C u v L : ℝ} (hC : 0 < C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hL : 0 ≤ L) (gap : v - u ≤ L) :
    (C - u) / (C + u) - (C - v) / (C + v) ≤ 2 * L / (C + L) := by
  have cu := add_pos_of_pos_of_nonneg hC hu
  have cv := add_pos_of_pos_of_nonneg hC hv
  have cl := add_pos_of_pos_of_nonneg hC hL
  rw [div_sub_div _ _ cu.ne' cv.ne', div_le_div_iff₀ (mul_pos cu cv) cl, ← sub_nonneg]
  calc
    0 ≤ 2 * (C ^ 2 * (L - (v - u)) + L * u * (2 * C + v)) :=
      mul_nonneg zero_le_two (add_nonneg (mul_nonneg (sq_nonneg C) (sub_nonneg.mpr gap))
        (mul_nonneg (mul_nonneg hL hu) (add_nonneg (mul_nonneg zero_le_two hC.le) hv)))
    _ = _ := by ring

/-- Equal measured moments bound the reference-rate gap when the retentions
are comparable at each site. -/
theorem diameter {m n : Model} {a : ℝ} (hm : m.Bounds) (hn : n.Bounds)
    (eq : m.measured = n.measured) (ha : 0 ≤ a) (hb : a ≤ 1)
    (sa : a*m.a.s ≤ n.a.s) (ta : a*n.a.s ≤ m.a.s)
    (sb : a*m.b.s ≤ n.b.s) (tb : a*n.b.s ≤ m.b.s) :
    |m.x - n.x| ≤ 2 * ((1-a) * size m) / (m.C + (1-a) * size m) := by
  have ba : m.a.B m.x = n.a.B n.x := congrArg (fun z => z.1.B) eq
  have bb : m.b.B m.x = n.b.B n.x := congrArg (fun z => z.2.1.B) eq
  have final : m.a.B m.x * m.b.B m.x + m.C = n.a.B n.x * n.b.B n.x + n.C :=
    congrArg (fun z => z.2.2) eq
  rw [ba, bb] at final
  have sameC : m.C = n.C := add_left_cancel final
  have sameSize : size m = size n := by rw [size, size, ba, bb]
  have fwd := weight_gap hm hn ba bb ha hb sa sb
  have rev := weight_gap hn hm ba.symm bb.symm ha hb ta tb
  rw [← sameSize] at rev
  have cap := (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨fwd, rev⟩)
  rw [Model.reference_inverse hm, Model.reference_inverse hn, ← sameC]
  exact abs_sub_le_iff.mpr
    ⟨reference_gap (covariance_pos hm) (product_pos hm).le (product_pos hn).le cap fwd,
     reference_gap (covariance_pos hm) (product_pos hn).le (product_pos hm).le cap rev⟩

end Paired.Stability
