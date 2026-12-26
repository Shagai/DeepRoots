import Near.Physical
import Near.Prescribed
import Near.Sampling

/-!
# A prescribed departure from independence

For each sufficiently small positive departure there are two admissible
models with the *same complete labelled law*. Which explanation has
independent errors depends on the sign of the association. The bounds on
the other design coordinates hold uniformly over these choices.
-/

noncomputable section
namespace Near

open Construction Sampling

/-- Properties shared by the two signs of the perturbation. The law and the
nuisance parameters can vary with the prescribed departure `d`. -/
structure Agreement (d : ℝ) (m n : Model) : Prop where
  firstValid : m.Valid
  secondValid : n.Valid
  switches : (m.x, m.a.r, m.b.r) = ((1/7 : ℝ), 6/7, 7/10) ∧
    (n.x, n.a.r, n.b.r) = ((1/3 : ℝ), 20/21, 1/2)
  copies : m.a.copy ≠ n.a.copy ∧ m.b.copy ≠ n.b.copy
  contrast : 1/20 < m.C
  rare : m.a.early < 28*d ∧ n.a.early < 68*d
  interior : 3/10 < m.b.early ∧ m.b.early < 97/100 ∧
    3/10 < n.b.early ∧ n.b.early < 97/100
  positive : ∀ r f g y z, 1/50000 < experiment m r f g y z
  equal : ∀ r f g y z, experiment m r f g y z = experiment n r f g y z

/-- Change only the normalized error product. -/
def scale (t : ℝ) (m : Model) : Model := { m with lam := t*m.lam }

theorem scale_match {m n : Model} (hmn : Match m n) (t : ℝ) :
    Match (scale t m) (scale t n) := by
  refine ⟨hmn.b2, hmn.b3, hmn.k, hmn.c2, hmn.c3, hmn.a2, hmn.a3, ?_, ?_, ?_, ?_⟩
  · exact (mul_assoc _ _ _).trans
      ((congrArg (t * ·) hmn.d0).trans (mul_assoc _ _ _).symm)
  · exact (mul_assoc _ _ _).trans
      ((congrArg (t * ·) hmn.d2).trans (mul_assoc _ _ _).symm)
  · exact (mul_assoc _ _ _).trans
      ((congrArg (t * ·) hmn.d3).trans (mul_assoc _ _ _).symm)
  · exact (mul_assoc _ _ _).trans
      ((congrArg (t * ·) hmn.d23).trans (mul_assoc _ _ _).symm)

private theorem scale_valid {m : Model} (hm : m.Valid) (h : m.lam ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) : (scale t m).Valid :=
  ⟨hm.x0, hm.x1, hm.left, hm.right, mul_pos ht hm.lam0,
   (mul_le_of_le_one_right ht.le h).trans ht'⟩

theorem error_floor (m : Model) (hm : m.Valid) (u v : Bool) :
    1/12 ≤ m.error (sgn u) (sgn v) := by
  have sign (i : Bool) : sgn i = 1 ∨ sgn i = -1 := by cases i <;> simp [sgn]
  exact (Model.error_floor hm (sign u) (sign v)).le

private theorem construct {p B d t : ℝ} (e : Root p B)
    (ht : 0 < t) (ht' : t ≤ 2) (hd : 1 - (right p B).lam ≤ d) :
    Agreement d (scale t (left p B)) (scale t (right p B)) := by
  have e₀ := (gap e).1
  have h₁ := scale_valid (valid e).1 (le_refl _) ht ht'
  have h₂ := scale_valid (valid e).2 (by linarith [e.p0]) ht ht'
  refine ⟨h₁, h₂, ⟨rfl, rfl⟩, (different e).2.2.2, excess e, ?_, early_three e,
    ?_, experiment_eq h₁ h₂ (scale_match (same e) t)⟩
  · obtain ⟨_, h, _, h'⟩ := early_two e
    change (left p B).a.early < 28*d ∧ (right p B).a.early < 68*d
    exact ⟨by linarith, by linarith⟩
  · intro r f i y z
    apply lt_of_lt_of_le _ (experiment_floor h₁ (by norm_num) (error_floor _ h₁) r f i y z)
    have lo := mul_lt_mul_of_pos e.g0 e.h0 (by norm_num) (by linarith [e.h0])
    simp only [scale, left, first]
    linarith only [lo]

/-- Exactly specified negative covariance after orienting both gains positively. -/
theorem below (d : ℝ) (hd : 0 < d) (hd' : d ≤ 4753/295570) :
    ∃ m n, Agreement d m n ∧ m.lam = 1 ∧ n.lam = 1 - d := by
  obtain ⟨p, B, e, gap_eq⟩ := prescribed d hd hd'
  refine ⟨_, _, construct e (t := 1) one_pos (by norm_num) gap_eq.le, ?_, ?_⟩
  · change (1 : ℝ) * 1 = 1
    exact one_mul 1
  · change 1 * (right p B).lam = 1 - d
    linarith

/-- Positive covariance is also possible, with independence at the larger rate.
The two common laws in `below` and `above` need not coincide. -/
theorem above (d : ℝ) (hd : 0 < d) (hd' : d ≤ 4753/295570) :
    ∃ m n, Agreement d m n ∧ m.lam = 1 + d ∧ n.lam = 1 := by
  have pos : 0 < 1 + d := by linarith
  have le : d / (1+d) ≤ d := (div_le_iff₀ pos).mpr (by nlinarith)
  obtain ⟨p, B, e, gap_eq⟩ := prescribed (d/(1+d)) (div_pos hd pos) (le.trans hd')
  refine ⟨_, _, construct e pos (by linarith) (gap_eq.le.trans le), mul_one _, ?_⟩
  change (1+d) * (right p B).lam = 1
  linarith [(eq_div_iff pos.ne').mp gap_eq]

/-- Any positive tolerance admits an exact rival separated by 4/21. -/
theorem near_independence (δ : ℝ) (hδ : 0 < δ) :
    ∃ d m n, 0 < d ∧ d < δ ∧ Agreement d m n ∧ m.lam = 1 ∧ n.lam = 1 - d := by
  let d := min (δ/2) (4753/295570)
  have h : 0 < d := lt_min (by linarith) (by norm_num)
  obtain ⟨m, n, hs⟩ := below d h (min_le_right _ _)
  exact ⟨d, m, n, h, (min_le_left _ _).trans_lt (by linarith), hs⟩

end Near
