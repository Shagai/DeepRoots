import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recovery from two local report panels and a final panel

The starting point is the real-valued moment map, with one unknown product
mean and one unknown joint timing mass per site. No cross-site report
moment enters this map. Primitive probabilities are outside this proof.
-/

noncomputable section

namespace Paired

/-- Seven measured products at a site. The subscript names the reading.
`B = E[RF]`, `L = E[RY]`, `H = E[FY]`, `J = E[YY']`, `K = E[RFYY']`. -/
structure Raw where
  B : ℝ
  L₁ : ℝ
  L₂ : ℝ
  H₁ : ℝ
  H₂ : ℝ
  J : ℝ
  K : ℝ

structure Summary where
  c₁ : ℝ
  c₂ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  T : ℝ
  V : ℝ

def Raw.normalize (z : Raw) : Summary :=
  ⟨z.L₁ / z.B, z.L₂ / z.B, z.H₁ - z.L₁ / z.B, z.H₂ - z.L₂ / z.B,
    z.K / z.B, z.J - z.K / z.B⟩

namespace Summary

def A (z : Summary) : ℝ := z.a₁ * z.a₂
def G (z : Summary) : ℝ := z.c₁ * z.c₂
def M (z : Summary) : ℝ := z.c₁ * z.a₂ + z.c₂ * z.a₁
def D (z : Summary) : ℝ := z.T - z.G
def E (z : Summary) : ℝ := z.V - z.M

def fromTiming (z : Summary) : ℝ :=
  Real.sqrt (z.V * z.A / (z.T * z.M - z.V * z.G))

def fromErrors (z : Summary) : ℝ :=
  2 * z.A / (z.E + Real.sqrt (z.E ^ 2 + 4 * z.D * z.A))

/-- Adjust a summary by a specified nonzero error multiplier. -/
def scale (z : Summary) (l : ℝ) : Summary :=
  {z with T := z.T / l, V := z.V / l}

end Summary

/-- Site switch `r`, copy probability `t`, gains `q`, early marginals `u`,
joint early mass `p`, and mean product of the two error signs `k`. -/
structure Site where
  r : ℝ
  t : ℝ
  q₁ : ℝ
  q₂ : ℝ
  u₁ : ℝ
  u₂ : ℝ
  p : ℝ
  k : ℝ

namespace Site

/-- These algebraic conditions need only a subset of the probability bounds.
A point satisfying them need not give valid joint tables. -/
structure Bounds (i : Site) : Prop where
  r0 : 0 < i.r
  r1 : i.r < 1
  t0 : 0 < i.t
  t1 : i.t < 1
  q1 : 0 < i.q₁
  q2 : 0 < i.q₂
  u10 : 0 < i.u₁
  u11 : i.u₁ < 1
  u20 : 0 < i.u₂
  u21 : i.u₂ < 1
  p0 : 0 ≤ i.p

def s (i : Site) : ℝ := (1 - i.t) * (1 - i.r)
def d (i : Site) : ℝ := i.u₁ + i.u₂ - 2 * i.p
def B (i : Site) (x : ℝ) : ℝ := i.t + x * (1 - i.t) * i.r

/-- Moment relations for one local panel at reference rate `x`. -/
def raw (i : Site) (x : ℝ) : Raw :=
  ⟨i.B x, i.q₁ * (1 - i.u₁) * i.B x, i.q₂ * (1 - i.u₂) * i.B x,
    i.q₁ * (1 - i.u₁ + i.s * i.u₁), i.q₂ * (1 - i.u₂ + i.s * i.u₂),
    i.k * (1 - i.d + i.s * i.d), i.k * (1 - i.d) * i.B x⟩

def summary (i : Site) : Summary :=
  ⟨i.q₁ * (1 - i.u₁), i.q₂ * (1 - i.u₂),
    i.s * i.q₁ * i.u₁, i.s * i.q₂ * i.u₂, i.k * (1 - i.d), i.s * i.k * i.d⟩

variable {i j : Site} {x y : ℝ}

lemma s_pos (h : i.Bounds) : 0 < i.s :=
  mul_pos (sub_pos.mpr h.t1) (sub_pos.mpr h.r1)

lemma B_pos (h : i.Bounds) (hx : 0 < x) : 0 < i.B x :=
  add_pos h.t0 (mul_pos (mul_pos hx (sub_pos.mpr h.t1)) h.r0)

theorem normalize (h : i.Bounds) (hx : 0 < x) :
    (i.raw x).normalize = i.summary := by
  simp only [Raw.normalize, raw, summary, mul_div_cancel_right₀ _ (B_pos h hx).ne',
    Summary.mk.injEq]
  exact ⟨trivial, trivial, by ring, by ring, trivial, by ring⟩

private lemma channel {q u z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    q = q * (1 - u) + z * q * u / z ∧ u = z * q * u / (z * q * u + q * (1 - u) * z) := by
  have h : z * q * u + q * (1 - u) * z = z * q := by ring
  constructor
  · rw [mul_assoc, mul_div_cancel_left₀ _ hz.ne']
    ring
  · rw [h, eq_div_iff (mul_pos hz hq).ne']
    ring

/-- The gain and timing equalities are consequences of the moment map. -/
theorem channels (h : i.Bounds) :
    i.q₁ = i.summary.c₁ + i.summary.a₁ / i.s ∧
    i.u₁ = i.summary.a₁ / (i.summary.a₁ + i.summary.c₁ * i.s) ∧
    i.q₂ = i.summary.c₂ + i.summary.a₂ / i.s ∧
    i.u₂ = i.summary.a₂ / (i.summary.a₂ + i.summary.c₂ * i.s) := by
  have a := channel (u := i.u₁) h.q1 (s_pos h)
  exact ⟨a.1, a.2, channel h.q2 (s_pos h)⟩

private lemma A_pos (h : i.Bounds) : 0 < i.summary.A :=
  mul_pos (mul_pos (mul_pos (s_pos h) h.q1) h.u10)
    (mul_pos (mul_pos (s_pos h) h.q2) h.u20)

/-- A homogeneous equation with no division by an unknown error product. -/
theorem timing_equation (ht : i.p = i.u₁ * i.u₂) :
    i.summary.V * i.summary.A =
      i.s ^ 2 * (i.summary.T * i.summary.M - i.summary.V * i.summary.G) := by
  simp only [Summary.A, Summary.M, Summary.G, summary, d, ht]
  ring

private theorem V_ne (h : i.Bounds) (ht : i.p = i.u₁ * i.u₂) (hk : i.k ≠ 0) :
    i.summary.V ≠ 0 := by
  have hd : i.d = i.u₁ * (1 - i.u₂) + i.u₂ * (1 - i.u₁) := by
    rw [d, ht]
    ring
  have pos : 0 < i.d := hd.symm ▸ add_pos (mul_pos h.u10 (sub_pos.mpr h.u21))
    (mul_pos h.u20 (sub_pos.mpr h.u11))
  exact mul_ne_zero (mul_ne_zero (s_pos h).ne' hk) pos.ne'

/-- Either sign of the nonzero mean product is allowed. -/
theorem timing_inverse (h : i.Bounds) (ht : i.p = i.u₁ * i.u₂) (hk : i.k ≠ 0) :
    i.summary.fromTiming = i.s := by
  have e := timing_equation ht
  have nz := mul_ne_zero (V_ne h ht hk) (A_pos h).ne'
  rw [e] at nz
  rw [Summary.fromTiming, (div_eq_iff (right_ne_zero_of_mul nz)).mpr e,
    Real.sqrt_sq (s_pos h).le]

theorem timing_unique (hi : i.Bounds) (hj : j.Bounds)
    (ti : i.p = i.u₁ * i.u₂) (tj : j.p = j.u₁ * j.u₂)
    (ki : i.k ≠ 0) (same : i.summary = j.summary) : i.s = j.s := by
  have v := V_ne hi ti ki
  rw [same] at v
  have kj : j.k ≠ 0 := by
    intro z
    exact v (by simp [summary, z])
  rw [← timing_inverse hi ti ki, ← timing_inverse hj tj kj, same]

/-- With independent errors the derivative at the physical root is
proportional to the joint early mass, which can vanish. -/
theorem error_equations (hk : i.k = i.q₁ * i.q₂) :
    i.summary.D * i.s ^ 2 + i.summary.E * i.s = i.summary.A ∧
    2 * i.summary.D * i.s + i.summary.E = 2 * i.s * i.q₁ * i.q₂ * i.p := by
  simp only [Summary.D, Summary.E, Summary.A, Summary.G, Summary.M, summary, d, hk]
  constructor <;> ring

/-- Rationalize the quadratic formula using the nonnegative derivative.
This also handles a linear equation and a double root. -/
theorem quadratic_inverse {D E A z : ℝ} (hA : 0 < A)
    (root : D * z ^ 2 + E * z = A) (branch : 0 ≤ 2 * D * z + E) :
    2 * A / (E + Real.sqrt (E ^ 2 + 4 * D * A)) = z := by
  have disc : E ^ 2 + 4 * D * A = (2 * D * z + E) ^ 2 := by
    linear_combination -4 * D * root
  rw [disc, Real.sqrt_sq branch]
  have e : 2 * A = z * (E + (2 * D * z + E)) := by linear_combination -2 * root
  have nz : 2 * A ≠ 0 := (mul_pos zero_lt_two hA).ne'
  rw [e] at nz
  exact (div_eq_iff (right_ne_zero_of_mul nz)).mpr e

theorem error_inverse (h : i.Bounds) (hk : i.k = i.q₁ * i.q₂) :
    i.summary.fromErrors = i.s := by
  obtain ⟨root, slope⟩ := error_equations hk
  apply quadratic_inverse (A_pos h) root
  rw [slope]
  exact mul_nonneg (mul_pos (mul_pos (mul_pos zero_lt_two (s_pos h)) h.q1) h.q2).le h.p0

theorem error_unique (hi : i.Bounds) (hj : j.Bounds)
    (ki : i.k = i.q₁ * i.q₂) (kj : j.k = j.q₁ * j.q₂)
    (same : i.summary = j.summary) : i.s = j.s := by
  rw [← error_inverse hi ki, ← error_inverse hj kj, same]

def multiplier (i : Site) : ℝ := i.k / (i.q₁ * i.q₂)

/-- With independent timing the multiplier can itself be read off the summary. -/
theorem timing_multiplier (h : i.Bounds) (ht : i.p = i.u₁ * i.u₂) :
    i.multiplier = i.summary.V / i.summary.M := by
  have pos : 0 < i.summary.M :=
    add_pos (mul_pos (mul_pos h.q1 (sub_pos.mpr h.u11))
      (mul_pos (mul_pos (s_pos h) h.q2) h.u20))
      (mul_pos (mul_pos h.q2 (sub_pos.mpr h.u21))
        (mul_pos (mul_pos (s_pos h) h.q1) h.u10))
  rw [multiplier, div_eq_div_iff (mul_pos h.q1 h.q2).ne' pos.ne']
  simp only [Summary.M, summary, d, ht]
  ring

/-- The independent-error formula extends to any specified nonzero multiplier
by dividing both report-product moments by that multiplier. -/
theorem calibrated_inverse {l : ℝ} (h : i.Bounds) (hl : l ≠ 0) (hk : i.multiplier = l) :
    (i.summary.scale l).fromErrors = i.s := by
  let j := {i with k := i.q₁ * i.q₂}
  have hj : j.Bounds := ⟨h.r0, h.r1, h.t0, h.t1, h.q1, h.q2,
    h.u10, h.u11, h.u20, h.u21, h.p0⟩
  have prod := (div_eq_iff (mul_pos h.q1 h.q2).ne').mp hk
  have hs : i.summary.scale l = j.summary := by
    simp only [Summary.scale, summary, j, d, s, Summary.mk.injEq, prod]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩ <;>
      rw [div_eq_iff hl] <;> ring
  rw [hs]
  exact error_inverse hj rfl

/-- A common choice at this site means either independent timing in both
candidates, or the same nonzero error multiplier in both candidates.
The first candidate's product must be nonzero in either case. -/
def Common (i j : Site) : Prop :=
  (i.p = i.u₁ * i.u₂ ∧ j.p = j.u₁ * j.u₂ ∧ i.k ≠ 0) ∨
  (∃ l : ℝ, l ≠ 0 ∧ i.multiplier = l ∧ j.multiplier = l)

theorem common_errors (hi : i.Bounds) (hj : j.Bounds)
    (ki : i.k = i.q₁ * i.q₂) (kj : j.k = j.q₁ * j.q₂) : i.Common j :=
  Or.inr ⟨1, one_ne_zero, by rw [multiplier, ki, div_self (mul_pos hi.q1 hi.q2).ne'],
    by rw [multiplier, kj, div_self (mul_pos hj.q1 hj.q2).ne']⟩

theorem local_unique (hi : i.Bounds) (hj : j.Bounds) (hx : 0 < x) (hy : 0 < y)
    (mode : i.Common j) (same : i.raw x = j.raw y) : i.s = j.s := by
  have e : i.summary = j.summary := by rw [← normalize hi hx, ← normalize hj hy, same]
  rcases mode with ⟨ti, tj, ki⟩ | ⟨l, hl, ki, kj⟩
  · exact timing_unique hi hj ti tj ki e
  · rw [← calibrated_inverse hi hl ki, ← calibrated_inverse hj hl kj, e]

/-- Changing the retention while keeping the summary fixed rescales
the two gains and the product by different factors. -/
theorem comparison_factors (hi : i.Bounds) (same : i.summary = j.summary) :
    let b := j.s / i.s - 1
    i.q₁ = j.q₁ * (1 + b * j.u₁) ∧
    i.q₂ = j.q₂ * (1 + b * j.u₂) ∧
    i.k = j.k * (1 + b * j.d) := by
  have hs := (s_pos hi).ne'
  have k : i.k = i.summary.T + i.summary.V / i.s := by
    simp only [summary]
    field_simp
    ring
  obtain ⟨q1, _, q2, _⟩ := channels hi
  rw [same] at q1 q2 k
  dsimp only
  rw [q1, q2, k]
  simp only [summary]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Exact multiplier comparison for two ordered retentions. The ratio
is strictly below one, even if the joint early mass is zero. -/
theorem comparison (hi : i.Bounds) (hj : j.Bounds) (same : i.summary = j.summary)
    (lt : i.s < j.s) (kj : j.k ≠ 0) :
    let b := j.s / i.s - 1
    1 - i.multiplier / j.multiplier =
        (2 * b * j.p + b ^ 2 * j.u₁ * j.u₂) / ((1 + b * j.u₁) * (1 + b * j.u₂)) ∧
    0 < 1 - i.multiplier / j.multiplier := by
  let b := j.s / i.s - 1
  have bp : 0 < b := sub_pos.mpr ((lt_div_iff₀ (s_pos hi)).mpr (by rwa [one_mul]))
  have f1 := add_pos zero_lt_one (mul_pos bp hj.u10)
  have f2 := add_pos zero_lt_one (mul_pos bp hj.u20)
  have q1 := hj.q1.ne'
  have q2 := hj.q2.ne'
  obtain ⟨a, c, k⟩ := comparison_factors hi same
  change i.q₁ = j.q₁ * (1 + b * j.u₁) at a
  change i.q₂ = j.q₂ * (1 + b * j.u₂) at c
  change i.k = j.k * (1 + b * j.d) at k
  have eq : 1 - i.multiplier / j.multiplier =
      (2 * b * j.p + b ^ 2 * j.u₁ * j.u₂) / ((1 + b * j.u₁) * (1 + b * j.u₂)) := by
    rw [multiplier, multiplier, a, c, k]
    unfold d
    field_simp [f1.ne', f2.ne']
    ring
  refine ⟨eq, ?_⟩
  rw [eq]
  exact div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_pos zero_lt_two bp).le hj.p0)
    (mul_pos (mul_pos (pow_pos bp 2) hj.u10) hj.u20)) (mul_pos f1 f2)

/-- The unobserved positive weight has two expressions. -/
theorem weight (i : Site) (x : ℝ) :
    1 - i.B x - i.s = (1 - x) * (1 - i.t) * i.r := by
  unfold B s
  ring

theorem copy_inverse (i : Site) (hx : x < 1) :
    i.t = i.B x - x * (1 - i.B x - i.s) / (1 - x) := by
  have h : x * (1 - i.B x - i.s) / (1 - x) = i.B x - i.t := by
    rw [div_eq_iff (sub_pos.mpr hx).ne', weight]
    unfold B
    ring
  rw [h, sub_sub_cancel]

theorem switch_inverse (h : i.Bounds) : i.r = 1 - i.s / (1 - i.t) := by
  rw [s, mul_div_cancel_left₀ _ (sub_pos.mpr h.t1).ne', sub_sub_cancel]

end Site

/-- Two sites with a common reference probability. The grouping flag is
absent because no summary in this experiment contains it. -/
structure Model where
  x : ℝ
  a : Site
  b : Site

namespace Model

structure Bounds (m : Model) : Prop where
  x0 : 0 < m.x
  x1 : m.x < 1
  a : m.a.Bounds
  b : m.b.Bounds

def C (m : Model) : ℝ :=
  (1 - m.x ^ 2) * (1 - m.a.t) * (1 - m.b.t) * m.a.r * m.b.r

def W (m : Model) : ℝ :=
  (1 - m.a.B m.x - m.a.s) * (1 - m.b.B m.x - m.b.s)

/-- The last coordinate is the measured final product E[F₂F₃]. -/
def measured (m : Model) : Raw × Raw × ℝ :=
  (m.a.raw m.x, m.b.raw m.x, m.a.B m.x * m.b.B m.x + m.C)

variable {m n : Model}

theorem reference_inverse (h : m.Bounds) :
    m.x = (m.C - m.W) / (m.C + m.W) := by
  have den : m.C + m.W =
      2 * (1 - m.x) * (1 - m.a.t) * (1 - m.b.t) * m.a.r * m.b.r := by
    rw [W, Site.weight, Site.weight]
    unfold C
    ring
  have pos : 0 < m.C + m.W := by
    rw [den]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr h.x1))
      (sub_pos.mpr h.a.t1)) (sub_pos.mpr h.b.t1)) h.a.r0) h.b.r0
  rw [eq_div_iff pos.ne', W, Site.weight, Site.weight]
  unfold C
  ring

private theorem site_unique {i j : Site} {x y : ℝ} (hi : i.Bounds) (hj : j.Bounds)
    (hx : x < 1) (hy : y < 1) (xx : x = y) (B : i.B x = j.B y) (s : i.s = j.s) :
    i.r = j.r ∧ i.t = j.t := by
  have t : i.t = j.t := by
    rw [i.copy_inverse hx, j.copy_inverse hy, B, s, xx]
  exact ⟨by rw [Site.switch_inverse hi, Site.switch_inverse hj, s, t], t⟩

/-- From equal measured moments and a common choice at each site, all three
switches and both copies agree. The choices at the two sites may differ. -/
theorem rates_unique (hm : m.Bounds) (hn : n.Bounds)
    (a : m.a.Common n.a) (b : m.b.Common n.b) (same : m.measured = n.measured) :
    m.x = n.x ∧ m.a.r = n.a.r ∧ m.b.r = n.b.r ∧ m.a.t = n.a.t ∧ m.b.t = n.b.t := by
  obtain ⟨e, f, g⟩ := (show m.a.raw m.x = n.a.raw n.x ∧ m.b.raw m.x = n.b.raw n.x ∧
    m.a.B m.x * m.b.B m.x + m.C = n.a.B n.x * n.b.B n.x + n.C from by
      simpa only [measured, Prod.mk.injEq] using same)
  have sa := Site.local_unique hm.a hn.a hm.x0 hn.x0 a e
  have sb := Site.local_unique hm.b hn.b hm.x0 hn.x0 b f
  have ba : m.a.B m.x = n.a.B n.x := congrArg Raw.B e
  have bb : m.b.B m.x = n.b.B n.x := congrArg Raw.B f
  rw [ba, bb] at g
  have c := add_left_cancel g
  have w : m.W = n.W := by rw [W, W, ba, bb, sa, sb]
  have xx : m.x = n.x := by rw [reference_inverse hm, reference_inverse hn, c, w]
  obtain ⟨ra, ta⟩ := site_unique hm.a hn.a hm.x1 hn.x1 xx ba sa
  obtain ⟨rb, tb⟩ := site_unique hm.b hn.b hm.x1 hn.x1 xx bb sb
  exact ⟨xx, ra, rb, ta, tb⟩

end Model
end Paired
