import Near.Monotone
import Near.Validity
import Mathlib.Tactic.Choose

/-!
# Prescribing the normalized departure

Along the unique solution of the matching equation, the departure is
continuous. Its upper estimate gives values arbitrarily close to zero,
and one rational solution anchors the other end of the interval.
-/

namespace Near.Construction

open Set

variable {I : Set ℝ} {β : ℝ → ℝ}

/-- Continuity of the residual and the weight in the formula for `rho`
along any continuous path inside the rectangle. -/
private theorem along (bc : ContinuousOn β I) (bounds : ∀ p ∈ I, Bounds p (β p)) :
    ContinuousOn (fun p => F p (β p)) I ∧
    ContinuousOn (fun p => w (h p (β p)) (s p (β p)) (k p (β p))) I := by
  have gc : ContinuousOn (fun p => g (β p)) I :=
    (continuousOn_const.sub bc).div_const (43/49)
  have jc : ContinuousOn (fun p => J (β p)) I :=
    continuousOn_const.sub (continuousOn_const.mul gc)
  have tc : ContinuousOn (fun p => T p (β p)) I :=
    (continuousOn_const.add (continuousOn_const.mul bc)).add continuousOn_id
  have nc : ContinuousOn (fun p => N p (β p)) I :=
    (continuousOn_const.mul jc).add (continuousOn_const.mul tc)
  have nz : ∀ p ∈ I, N p (β p) ≠ 0 := fun p hp => (bounds p hp).npos.ne'
  have hc : ContinuousOn (fun p => h p (β p)) I := tc.div nc nz
  have kc : ContinuousOn (fun p => k p (β p)) I :=
    (continuousOn_const.mul (continuousOn_const.add (gc.mul continuousOn_id))).div nc nz
  have xc : ContinuousOn (fun p => X p (β p)) I :=
    continuousOn_const.add (continuousOn_const.mul hc)
  have zc : ContinuousOn (fun p => Z p (β p)) I :=
    ((continuousOn_const.mul hc).sub continuousOn_const).div_const 7
  have sc : ContinuousOn (fun p => s p (β p)) I :=
    (bc.sub (continuousOn_const.mul continuousOn_id)).div ((kc.mul xc).sub bc)
      (fun p hp => (bounds p hp).denom.ne')
  refine ⟨?_, (hc.mul sc).mul kc⟩
  exact ((continuousOn_id.add continuousOn_const).sub bc).sub
    (((sc.div (continuousOn_const.add sc)
      (fun p hp => (add_pos one_pos (bounds p hp).spos).ne')).mul kc).mul zc)

/-- Evaluating the residual at a fixed solution bounds the change in the root
as the parameter varies. -/
theorem root_continuous (sol : ∀ p ∈ I, Root p (β p)) : ContinuousOn β I := by
  intro p hp
  have hb : β p ∈ Icc (4/5) (9/10) := ⟨(sol p hp).b0, (sol p hp).b1⟩
  have fixed : ContinuousOn (fun q => F q (β p)) I :=
    (along (β := fun _ => β p) continuousOn_const
      (fun q hq => rectangle (sol q hq).p0 (sol q hq).p1 hb)).1
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, near⟩ := Metric.continuousWithinAt_iff.mp (fixed p hp)
    (4/5*ε) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro q hq hqp
  have small : dist (F q (β p)) (F p (β p)) < 4/5*ε := near hq hqp
  rw [Real.dist_eq, (sol p hp).zero, sub_zero] at small
  rw [Real.dist_eq]
  linarith only [root_distance (sol q hq) hb, small]

/-- The normalized departure is continuous along the solution. -/
theorem departure_continuous (sol : ∀ p ∈ I, Root p (β p)) :
    ContinuousOn (fun p => 1 - (right p (β p)).lam) I := by
  have wc := (along (root_continuous sol) (fun p hp =>
    rectangle (sol p hp).p0 (sol p hp).p1 ⟨(sol p hp).b0, (sol p hp).b1⟩)).2
  have nz : ∀ p ∈ I, w (h p (β p)) (s p (β p)) (k p (β p)) + 3500/243*p ≠ 0 := by
    intro p hp
    have e := sol p hp
    have hh : 0 < h p (β p) := by linarith only [e.h0]
    have hs : 0 < s p (β p) := by linarith only [e.s0]
    have hk : 0 < k p (β p) := by linarith only [e.k0]
    have hpos := e.p0
    unfold w
    positivity
  exact continuousOn_const.sub ((wc.add (continuousOn_const.mul continuousOn_id)).div
    (wc.add (continuousOn_const.mul continuousOn_id)) nz)

/-- An exact rational point of the continuous family. -/
theorem anchor :
    Root (7/706) (59771/69188) ∧
    1 - (right (7/706) (59771/69188)).lam = 4753/295570 := by
  constructor
  · apply (rectangle (by norm_num) (by norm_num) (by norm_num [mem_Icc])).certify
    norm_num [F, s, k, X, Z, h, N, T, J, g]
  · norm_num [right, second, rho, w, s, k, X, h, N, T, J, g]

/-- Each prescribed positive departure up to the rational anchor is attained.
The intermediate value argument leaves open whether `p` is unique. -/
theorem prescribed (d : ℝ) (hd : 0 < d) (hd' : d ≤ 4753/295570) :
    ∃ p B : ℝ, Root p B ∧ 1 - (right p B).lam = d := by
  let I := Icc (d/13) (7/706)
  have order : d/13 ≤ 7/706 := by linarith only [hd']
  have roots : ∀ p ∈ I, ∃ B, Root p B := by
    intro p hp
    exact exists_root p (by linarith only [hd, hp.1]) (by linarith only [hp.2])
  choose! β sol using roots
  have low : 1 - (right (d/13) (β (d/13))).lam ≤ d := by
    have small := (gap (sol _ (left_mem_Icc.mpr order))).2
    linarith only [small]
  have high : d ≤ 1 - (right (7/706) (β (7/706))).lam := by
    rw [root_unique (sol _ (right_mem_Icc.mpr order)) anchor.1, anchor.2]
    exact hd'
  obtain ⟨p, hp, eq⟩ := intermediate_value_Icc order (departure_continuous sol) ⟨low, high⟩
  exact ⟨p, β p, sol p hp, eq⟩

end Near.Construction
