import DeepRoots.Histories

/-!
# Decisions based only on the observations

A single kernel can use all the observations and arbitrary internal
randomness. Probability left over after the three calls counts as a miss.
-/

noncomputable section
namespace DeepRoots
open Story

/-- A randomized rule. Its input does not include the true history. -/
structure Rule (α : Type) where
  call : α → Story → ℝ
  nonneg : ∀ x h, 0 ≤ call x h
  budget : ∀ x, call x H1 + call x H2 + call x H3 ≤ 1

namespace Rule

variable {α : Type} [Fintype α]

def called (r : Rule α) (x : α) : ℝ := r.call x H1 + r.call x H2 + r.call x H3

def success (r : Rule α) (model : Story → Law α) (h : Story) : ℝ :=
  (model h).expect fun x => r.call x h

def mean (r : Rule α) (model : Story → Law α) : ℝ :=
  (r.success model H1 + r.success model H2 + r.success model H3) / 3

theorem success_nonneg (r : Rule α) (m : Story → Law α) (h : Story) :
    0 ≤ r.success m h :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((m h).nonneg x) (r.nonneg x h)

/-- Generic equality for a constant statistical experiment. -/
theorem success_sum (r : Rule α) (m : Story → Law α) (same : ∀ h k, m h = m k) :
    r.success m H1 + r.success m H2 + r.success m H3 = (m H1).expect r.called := by
  unfold success called
  rw [same H2 H1, same H3 H1, Law.expect_add, Law.expect_add]

theorem sum_le_one (r : Rule α) (m : Story → Law α) (same : ∀ h k, m h = m k) :
    r.success m H1 + r.success m H2 + r.success m H3 ≤ 1 := by
  rw [r.success_sum m same]
  exact (Law.expect_mono (m H1) (f := r.called) (g := fun _ => 1) r.budget).trans_eq
    ((m H1).expect_const 1)

/-- Any prior is allowed. B is an upper bound on its three masses. -/
theorem weighted (r : Rule α) (m : Story → Law α) (same : ∀ h k, m h = m k)
    (w : Story → ℝ) (hw : ∀ h, 0 ≤ w h) (B : ℝ) (cap : ∀ h, w h ≤ B) :
    w H1 * r.success m H1 + w H2 * r.success m H2 + w H3 * r.success m H3 ≤ B := by
  have le (h : Story) := mul_le_mul_of_nonneg_right (cap h) (r.success_nonneg m h)
  calc
    _ ≤ B * r.success m H1 + B * r.success m H2 + B * r.success m H3 :=
      add_le_add (add_le_add (le H1) (le H2)) (le H3)
    _ = B * (r.success m H1 + r.success m H2 + r.success m H3) := by ring
    _ ≤ B := mul_le_of_le_one_right (le_trans (hw H1) (cap H1)) (r.sum_le_one m same)

/-- Guess uniformly without observing the data. -/
def uniform (α : Type) : Rule α where
  call _ _ := 1/3
  nonneg _ _ := by norm_num
  budget _ := by norm_num

theorem uniform_success (m : Story → Law α) (h : Story) :
    (uniform α).success m h = 1/3 := (m h).expect_const _

end Rule

variable (p : Rates) (n : ℕ) (r : Rule (Fin n → Word))

/-- Sharp identity, even if abstention depends on the whole sample. -/
theorem mean_eq_coverage_div_three :
    r.mean (experiment p n) = ((experiment p n H1).expect r.called) / 3 := by
  rw [Rule.mean, r.success_sum _ (experiment_eq p n)]

/-- The benchmark result. No equality of input distributions is assumed here. -/
theorem one_third : r.mean (experiment p n) ≤ 1/3 := by
  unfold Rule.mean
  linarith [r.sum_le_one _ (experiment_eq p n)]

theorem worst_case :
    ∃ h, r.success (experiment p n) h ≤ 1/3 := by
  by_contra! bad
  have bound := one_third p n r
  unfold Rule.mean at bound
  linarith [bad H1, bad H2, bad H3]

/-- In particular the uniform 80 percent guarantee fails. -/
theorem no_eighty :
    ¬ ∀ h, 4/5 ≤ r.success (experiment p n) h := by
  intro good
  obtain ⟨h, upper⟩ := worst_case p n r
  linarith [good h]

/-- The one-third worst-case ceiling can be attained at every sample size. -/
theorem sharp :
    ∃ a : Rule (Fin n → Word), ∀ h, a.success (experiment p n) h = 1/3 :=
  ⟨Rule.uniform _, Rule.uniform_success _⟩

/-- With other prior weights, no rule beats the largest prior weight. -/
theorem prior_ceiling (w : Story → ℝ) (hw : ∀ h, 0 ≤ w h) :
    w H1 * r.success (experiment p n) H1 + w H2 * r.success (experiment p n) H2 +
      w H3 * r.success (experiment p n) H3 ≤ max (max (w H1) (w H2)) (w H3) := by
  apply Rule.weighted r _ (experiment_eq p n) w hw
  intro h
  cases h
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Calling a fixed history without using the sample. -/
def Rule.always (α : Type) (h : Story) : Rule α where
  call _ k := hit h k
  nonneg _ k := by unfold hit; split <;> norm_num
  budget _ := by cases h <;> simp [hit]

theorem Rule.always_success {α : Type} [Fintype α] (h k : Story) (m : Story → Law α) :
    (Rule.always α h).success m k = hit h k :=
  (m k).expect_const _

/-- The prior ceiling is exact. A constant call can attain it. -/
theorem prior_sharp (w : Story → ℝ) :
    ∃ a : Rule (Fin n → Word),
      w H1 * a.success (experiment p n) H1 + w H2 * a.success (experiment p n) H2 +
        w H3 * a.success (experiment p n) H3 = max (max (w H1) (w H2)) (w H3) := by
  rcases le_total (max (w H1) (w H2)) (w H3) with ge | le
  · refine ⟨Rule.always _ H3, ?_⟩
    rw [max_eq_right ge]
    simp [Rule.always_success, hit]
  rw [max_eq_left le]
  rcases le_total (w H1) (w H2) with ge' | le'
  · refine ⟨Rule.always _ H2, ?_⟩
    rw [max_eq_right ge']
    simp [Rule.always_success, hit]
  · refine ⟨Rule.always _ H1, ?_⟩
    rw [max_eq_left le']
    simp [Rule.always_success, hit]

end DeepRoots
