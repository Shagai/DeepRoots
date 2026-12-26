import Near.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of the matching parameter

On the whole search interval the denominators in the residual are positive.
The residual has opposite signs at the endpoints, so continuity gives a
solution for each admissible positive `p`. No choice of a unique root is needed.
-/

namespace Near.Construction

open Set

/-- The bounds needed for the sign and continuity arguments, together with
the remaining conditions for a zero to give a valid solution. -/
structure Bounds (p B : ℝ) : Prop where
  npos : 0 < N p B
  denom : 0 < k p B * X p B - B
  spos : 0 < s p B
  kpos : 0 < k p B
  x0 : 4 < X p B
  z0 : 1/5 < Z p B
  z1 : Z p B < 1/3
  certify : F p B = 0 → Root p B

/-- Control the fractions uniformly, before choosing a zero of the residual. -/
theorem rectangle {p B : ℝ} (hp : 0 < p) (hp' : p ≤ 1/100)
    (hb : B ∈ Icc (4/5) (9/10)) : Bounds p B := by
  obtain ⟨b0, b1⟩ := hb
  have g0 : 11/100 < g B := by unfold g; linarith only [b1]
  have g1 : g B < 23/100 := by unfold g; linarith only [b0]
  have j0 : 4/5 < J B := by unfold J; linarith only [g1]
  have j1 : J B < 91/100 := by unfold J; linarith only [g0]
  have t0 : 39/25 < T p B := by unfold T; linarith only [b0, hp]
  have t1 : T p B < 83/50 := by unfold T; linarith only [b1, hp']
  have npos : 0 < N p B := by unfold N; linarith only [j0, t0]
  have h0 : 4/5 < h p B := by
    apply (lt_div_iff₀ npos).2
    unfold N
    linarith only [t0, j1]
  have h1 : h p B < 17/20 := by
    apply (div_lt_iff₀ npos).2
    unfold N
    linarith only [t1, j0]
  have gp0 := mul_pos (show 0 < g B by linarith only [g0]) hp
  have gp1 : g B * p < 23/100 * (1/100) :=
    mul_lt_mul_of_pos_of_nonneg' g1 hp' hp (by norm_num)
  have k0 : 7/25 < k p B := by
    apply (lt_div_iff₀ npos).2
    unfold N
    linarith only [gp0, j1, t1]
  have k1 : k p B < 1/3 := by
    apply (div_lt_iff₀ npos).2
    unfold N
    linarith only [gp1, j0, t0]
  have x0 : 4 < X p B := by unfold X; linarith only [h0]
  have x1 : X p B < 9/2 := by unfold X; linarith only [h1]
  have z0 : 1/5 < Z p B := by unfold Z; linarith only [h0]
  have z1 : Z p B < 1/3 := by unfold Z; linarith only [h1]
  have kpos : 0 < k p B := by linarith only [k0]
  have kx0 := mul_lt_mul_of_pos k0 x0 (by norm_num) (by linarith only [x0])
  have kx1 := mul_lt_mul_of_pos k1 x1 kpos (by norm_num)
  have denom : 0 < k p B * X p B - B := by linarith only [kx0, b1]
  have s0 : 1/7 < s p B := by
    apply (lt_div_iff₀ denom).2
    linarith only [kx1, b0, hp']
  have s1 : s p B < 5 := by
    apply (div_lt_iff₀ denom).2
    linarith only [kx0, b1, hp]
  have spos : 0 < s p B := by linarith only [s0]
  exact ⟨npos, denom, spos, kpos, x0, z0, z1, fun hz =>
    ⟨hp, hp', b0, b1, g0, g1, h0, h1, k0, k1, s0, s1, npos, denom, hz⟩⟩

/-- The correction subtracted in `F` is strictly between zero and `B / 12`. -/
private theorem correction {p B : ℝ} (hp : 0 < p) (a : Bounds p B) :
    s p B / (1 + s p B) * k p B * Z p B ∈ Ioo 0 (B / 12) := by
  have pos : 0 < 1 + s p B := add_pos one_pos a.spos
  have u := mul_pos (div_pos a.spos pos) a.kpos
  refine ⟨mul_pos u (by linarith only [a.z0]), ?_⟩
  have cancel : s p B * (k p B * X p B - B) = B - 480/7 * p :=
    div_mul_cancel₀ _ a.denom.ne'
  have bound : s p B / (1 + s p B) * k p B * X p B < B := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ pos]
    linarith only [cancel, hp]
  linarith only [bound, mul_lt_mul_of_pos_left a.x0 u, mul_lt_mul_of_pos_left a.z1 u]

/-- Each quotient is continuous on the search interval because its denominator
is strictly positive there. -/
private theorem residual_continuous {p : ℝ}
    (bounds : ∀ B ∈ Icc (4/5) (9/10), Bounds p B) :
    ContinuousOn (F p) (Icc (4/5) (9/10)) := by
  let I := Icc (4/5 : ℝ) (9/10)
  have gc : ContinuousOn g I :=
    (continuousOn_const.sub continuousOn_id).div_const (43/49)
  have jc : ContinuousOn J I := continuousOn_const.sub (continuousOn_const.mul gc)
  have tc : ContinuousOn (T p) I :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  have nc : ContinuousOn (N p) I :=
    (continuousOn_const.mul jc).add (continuousOn_const.mul tc)
  have nz : ∀ B ∈ I, N p B ≠ 0 := fun B hb => (bounds B hb).npos.ne'
  have hc : ContinuousOn (h p) I := tc.div nc nz
  have kc : ContinuousOn (k p) I :=
    (continuousOn_const.mul (continuousOn_const.add (gc.mul continuousOn_const))).div nc nz
  have xc : ContinuousOn (X p) I := continuousOn_const.add (continuousOn_const.mul hc)
  have zc : ContinuousOn (Z p) I :=
    ((continuousOn_const.mul hc).sub continuousOn_const).div_const 7
  have sc : ContinuousOn (s p) I :=
    (continuousOn_id.sub continuousOn_const).div ((kc.mul xc).sub continuousOn_id)
      (fun B hb => (bounds B hb).denom.ne')
  exact (continuousOn_const.sub continuousOn_id).sub
    (((sc.div (continuousOn_const.add sc)
      (fun B hb => (add_pos one_pos (bounds B hb).spos).ne')).mul kc).mul zc)

/-- For each admissible positive `p` the matching equation has a solution with
all the stated bounds on the model parameters. -/
theorem exists_root (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1/100) : ∃ B : ℝ, Root p B := by
  have order : (4/5 : ℝ) ≤ 9/10 := by norm_num
  have bounds : ∀ B ∈ Icc (4/5) (9/10), Bounds p B := fun _ hb => rectangle hp hp' hb
  have left : 0 < F p (4/5) := by
    have small := (correction hp (bounds _ (left_mem_Icc.mpr order))).2
    unfold F
    linarith only [hp, small]
  have right : F p (9/10) < 0 := by
    have pos := (correction hp (bounds _ (right_mem_Icc.mpr order))).1
    unfold F
    linarith only [hp', pos]
  obtain ⟨B, hb, hz⟩ :=
    intermediate_value_Icc' order (residual_continuous bounds) ⟨right.le, left.le⟩
  exact ⟨B, (bounds B hb).certify hz⟩

end Near.Construction
