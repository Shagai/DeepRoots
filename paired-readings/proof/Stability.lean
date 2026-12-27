import Timing
import Diameter
import Experiment

/-!
# A margin on one early probability

The two explanatory mechanisms need not name the same kind of independence.
The comparison is imposed only at sites with different retentions. In the
error-independent explanation it is enough to control the four timing cells.
The resulting bound is on the population identified set.
-/

noncomputable section
namespace Paired.Stability
open Paired.Panels Paired.Experiment

def relative (i : Site) (ε : ℝ) : Prop :=
  ∀ e f, |time i e f - product (time i) e f| ≤ ε * product (time i) e f

/-- The four absolute discrepancies are equal. Select the smallest product mass. -/
theorem min_product {i : Site} {ε : ℝ} (h : relative i ε) : departure i ε := by
  have table (e f : Bool) :
      |i.p - i.u₁*i.u₂| ≤ ε * (if e then i.u₁ else 1-i.u₁) *
        (if f then i.u₂ else 1-i.u₂) := by
    have z := h e f
    have a : product (time i) e f =
        (if e then i.u₁ else 1-i.u₁) * (if f then i.u₂ else 1-i.u₂) := by
      cases e <;> cases f <;> simp only [product, time, Bool.false_eq_true, if_false, if_true] <;> ring
    have b : |time i e f - product (time i) e f| = |i.p - i.u₁*i.u₂| := by
      rw [a]
      cases e <;> cases f
      · apply congrArg abs
        simp [time]
        ring
      · rw [← abs_neg (i.p - _)]
        apply congrArg abs
        simp [time]
        ring
      · rw [← abs_neg (i.p - _)]
        apply congrArg abs
        simp [time]
        ring
      · rfl
    rwa [b, a, ← mul_assoc] at z
  unfold departure small
  rcases le_total i.u₁ (1-i.u₁) with h₁|h₁ <;>
    rcases le_total i.u₂ (1-i.u₂) with h₂|h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    exact table true true
  · rw [min_eq_left h₁, min_eq_right h₂]
    exact table true false
  · rw [min_eq_right h₁, min_eq_left h₂]
    exact table false true
  · rw [min_eq_right h₁, min_eq_right h₂]
    exact table false false

/-- The extra information is needed only where retentions differ. -/
def guard (i j : Site) (ε μ : ℝ) : Prop :=
  allowed i ∧ allowed j ∧ (i.s ≠ j.s → μ ≤ largest i j ∧
    (i.k = i.q₁*i.q₂ → relative i ε) ∧ (j.k = j.q₁*j.q₂ → relative j ε))

def scale (ε μ : ℝ) := Real.sqrt (max 0 (1 - 2*ε/μ))

lemma scale_le {ε μ : ℝ} (he : 0 ≤ ε) (hm : 0 < μ) : scale ε μ ≤ 1 := by
  have nonneg := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) hm.le
  unfold scale
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · rw [one_pow]
    exact max_le zero_le_one (sub_le_self _ nonneg)

private lemma compare_ratio {s t ε μ u : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hm : 0 < μ) (hu : μ ≤ u)
    (h : (1 - (min s t / max s t)^2) * u ≤ 2*ε) :
    scale ε μ * s ≤ t ∧ scale ε μ * t ≤ s := by
  have hmin := lt_min hs ht
  have hmax := hs.trans_le (le_max_left s t)
  have l : min s t / max s t ≤ 1 :=
    (div_le_one hmax).mpr ((min_le_left _ _).trans (le_max_left _ _))
  have p := div_pos hmin hmax
  have b : 0 ≤ 1 - (min s t / max s t)^2 := by nlinarith
  have c := (mul_le_mul_of_nonneg_left hu b).trans h
  have d := (le_div_iff₀ hm).mpr c
  have a : scale ε μ ≤ min s t / max s t := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨p.le, max_le (sq_nonneg _) ?_⟩
    linarith only [d]
  have z := (le_div_iff₀ hmax).mp a
  have hscale : 0 ≤ scale ε μ := Real.sqrt_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hscale).trans
           (z.trans (min_le_right _ _)),
         (mul_le_mul_of_nonneg_left (le_max_right _ _) hscale).trans
           (z.trans (min_le_left _ _))⟩

theorem comparable {i j : Site} {ε μ : ℝ}
    (hi : i.Bounds) (hj : j.Bounds) (eq : i.summary = j.summary)
    (he : 0 ≤ ε) (hm : 0 < μ) (g : guard i j ε μ) :
    scale ε μ * i.s ≤ j.s ∧ scale ε μ * j.s ≤ i.s := by
  by_cases same : i.s = j.s
  · rw [same]
    have r := mul_le_of_le_one_left (Site.s_pos hj).le (scale_le he hm)
    exact ⟨r,r⟩
  obtain ⟨hi', hj', extra⟩ := g
  obtain ⟨large, a, b⟩ := extra same
  rcases hi' with ⟨ti,ki⟩|ei <;> rcases hj' with ⟨tj,kj⟩|ej
  · exact (same (Site.timing_unique hi hj ti tj ki eq)).elim
  · exact compare_ratio (Site.s_pos hi) (Site.s_pos hj) hm large
      (local_bound hi hj eq ti ki ej he (min_product (b ej)))
  · have r : μ ≤ largest j i := by
      unfold largest at *
      rw [max_comm]
      exact large
    exact (compare_ratio (Site.s_pos hj) (Site.s_pos hi) hm r
      (local_bound hj hi eq.symm tj kj ei he (min_product (a ei)))).symm
  · exact (same (Site.error_unique hi hj ei ej eq)).elim

/-- The disjunction at both sites and one early floor per changed site
give a diameter bound on the full set of observationally equivalent rates. -/
theorem stability
    {m n : Model} {ε μ : ℝ} {i j : Bool} (hm : m.Bounds) (hn : n.Bounds)
    (eq : sample m i = sample n j) (he : 0 ≤ ε) (hu : 0 < μ)
    (ga : guard m.a n.a ε μ) (gb : guard m.b n.b ε μ) :
    let D := (1 - scale ε μ) * size m
    |m.x - n.x| ≤ min 1 (2 * D / (m.C + D)) := by
  have h := (all_cells m n i j).mp eq
  have sa : m.a.summary = n.a.summary := by
    rw [← Site.normalize hm.a hm.x0, ← Site.normalize hn.a hn.x0]
    exact congrArg Raw.normalize (congrArg Prod.fst h)
  have sb : m.b.summary = n.b.summary := by
    rw [← Site.normalize hm.b hm.x0, ← Site.normalize hn.b hn.x0]
    exact congrArg Raw.normalize (congrArg Prod.fst (congrArg Prod.snd h))
  have r := comparable hm.a hn.a sa he hu ga
  have s := comparable hm.b hn.b sb he hu gb
  refine le_min ?_ (diameter hm hn h (Real.sqrt_nonneg _) (scale_le he hu) r.1 r.2 s.1 s.2)
  rw [abs_le]
  constructor <;> linarith only [hm.x0, hm.x1, hn.x0, hn.x1]

end Paired.Stability
