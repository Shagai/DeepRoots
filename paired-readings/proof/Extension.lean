import Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Matching local reports under different independence assumptions

We use the symmetric two-report subfamily. Timing and error tables have
equal marginals within each table. Their association parameters are changes
in a single diagonal atom, with alternating signs on the other three atoms.
The exact summary and raw moment types are those of `Paired`.
-/

noncomputable section
namespace Paired.Extension

/-- `true` means early for timings or positive for error signs. -/
structure Table where
  h : ℝ
  shift : ℝ

namespace Table

def margin (a : Table) (e : Bool) : ℝ := if e then a.h else 1 - a.h

def product (a : Table) (e f : Bool) : ℝ := a.margin e * a.margin f

def cell (a : Table) (e f : Bool) : ℝ :=
  a.product e f + if e = f then a.shift else -a.shift

def Independent (a : Table) : Prop := ∀ e f, a.cell e f = a.product e f

/-- Each cell uses the product of this table's own two marginal masses. -/
def Near (a : Table) (ε : ℝ) : Prop :=
  ∀ e f, 0 < a.product e f ∧ 0 < a.cell e f ∧ |a.cell e f / a.product e f - 1| < ε

theorem margins (a : Table) (e : Bool) :
    a.cell e true + a.cell e false = a.margin e ∧
    a.cell true e + a.cell false e = a.margin e := by
  cases e <;> simp [cell, product, margin] <;> constructor <;> ring

theorem total (a : Table) :
    a.cell true true + a.cell true false + (a.cell false true + a.cell false false) = 1 := by
  rw [(a.margins true).1, (a.margins false).1]
  simp [margin]

theorem independent_iff (a : Table) : a.Independent ↔ a.shift = 0 := by
  constructor
  · intro h
    simpa [cell] using h true true
  · intro h e f
    simp [cell, h]

/-- A bound relative to the smallest product cell suffices. -/
theorem near_of_shift {a : Table} {l b ε : ℝ}
    (hl : 0 < l) (hm : l ≤ a.h) (hn : l ≤ 1 - a.h)
    (hb : 0 < b) (hcap : b ≤ 1 / 4) (hε : b ≤ ε) (hδ : |a.shift| < b * l ^ 2) :
    a.Near ε ∧ ∀ e f, 3 / 4 * l ^ 2 < a.cell e f := by
  have bound (e : Bool) : l ≤ a.margin e := by
    cases e
    · exact hn
    · exact hm
  have low (e f : Bool) : l ^ 2 ≤ a.product e f := by
    rw [sq]
    exact mul_le_mul (bound e) (bound f) hl.le (hl.le.trans (bound e))
  have delta (e f : Bool) : |a.cell e f - a.product e f| < b * l ^ 2 := by
    rw [cell, add_sub_cancel_left]
    split
    · exact hδ
    · rwa [abs_neg]
  have pos (e f : Bool) : 3 / 4 * l ^ 2 < a.cell e f := by
    have diff := (abs_lt.mp (delta e f)).1
    have cap := mul_le_mul_of_nonneg_right hcap (sq_nonneg l)
    linarith only [diff, cap, low e f]
  refine ⟨?_, pos⟩
  intro e f
  have hp := (pow_pos hl 2).trans_le (low e f)
  refine ⟨hp, lt_trans (by positivity) (pos e f), ?_⟩
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact (delta e f).trans_le (mul_le_mul hε (low e f) (sq_nonneg l) (hb.le.trans hε))

end Table

/-- Common gain and early probability for the two reports, with separate
timing and error perturbations. The moment map assumes exogeneity. -/
structure Report where
  q : ℝ
  u : ℝ
  τ : ℝ
  η : ℝ

namespace Report

def times (a : Report) : Table := ⟨a.u, a.τ⟩
def errors (a : Report) : Table := ⟨(1 + a.q) / 2, a.η⟩

def p (a : Report) : ℝ := a.u ^ 2 + a.τ
def k (a : Report) : ℝ := a.q ^ 2 + 4 * a.η
def d (a : Report) : ℝ := a.u + a.u - 2 * a.p

/-- The timing parameters are the early marginals, joint early mass and
total probability of disagreement of the two flags. -/
theorem timing_moments (a : Report) :
    a.times.margin true = a.u ∧ a.times.cell true true = a.p ∧
    a.times.cell true false + a.times.cell false true = a.d := by
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp [times, Table.cell, Table.product, Table.margin, d, p] <;> ring

/-- The two marginal sign means and the product mean arise from the
specified error table. The row and column margins coincide. -/
theorem error_moments (a : Report) :
    a.errors.margin true - a.errors.margin false = a.q ∧
    a.errors.cell true true - a.errors.cell true false -
      a.errors.cell false true + a.errors.cell false false = a.k := by
  constructor <;> simp [errors, Table.cell, Table.product, Table.margin, k] <;> ring

/-- The explicit cells use the same coordinates as the moment map. -/
theorem time_cells (a : Report) :
    a.times.cell true true = a.p ∧
    a.times.cell true false = a.u - a.p ∧
    a.times.cell false true = a.u - a.p ∧
    a.times.cell false false = 1 - a.u - a.u + a.p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [times, Table.cell, Table.product, Table.margin, p] <;> ring

theorem error_cells (a : Report) :
    a.errors.cell true true = (1 + a.q + a.q + a.k) / 4 ∧
    a.errors.cell true false = (1 - a.k) / 4 ∧
    a.errors.cell false true = (1 - a.k) / 4 ∧
    a.errors.cell false false = (1 - a.q - a.q + a.k) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [errors, Table.cell, Table.product, Table.margin, k] <;> ring

theorem timing_independent (a : Report) : a.times.Independent ↔ a.p = a.u * a.u := by
  rw [Table.independent_iff]
  simp [times, p, sq]

theorem error_independent (a : Report) : a.errors.Independent ↔ a.k = a.q * a.q := by
  rw [Table.independent_iff]
  simp [errors, k, sq]

/-- The strict bounds strengthen the requested open unit intervals. -/
structure Admissible (a : Report) (ε : ℝ) : Prop where
  q0 : 1 / 4 < a.q
  q1 : a.q < 5 / 16
  u0 : 0 < a.u
  u1 : a.u < 1 / 4
  early : a.u < ε
  k0 : 0 < a.k
  timeNear : a.times.Near ε
  errorNear : a.errors.Near ε
  floor : ∀ e f, 1 / 12 < a.errors.cell e f

def summary (a : Report) (s : ℝ) : Summary :=
  ⟨a.q * (1 - a.u), a.q * (1 - a.u), s * a.q * a.u, s * a.q * a.u,
    a.k * (1 - a.d), s * a.k * a.d⟩

/-- Restore the unnormalized moments at the common final margin B. -/
def raw (a : Report) (s B : ℝ) : Raw :=
  let z := a.summary s
  ⟨B, z.c₁ * B, z.c₂ * B, z.c₁ + z.a₁, z.c₂ + z.a₂, z.T + z.V, z.T * B⟩

/-- The six numbers really are the normalized coordinates for positive B. -/
theorem normalize (a : Report) (s : ℝ) {B : ℝ} (hB : 0 < B) :
    (a.raw s B).normalize = a.summary s := by
  simp [raw, Raw.normalize, mul_div_cancel_right₀ _ hB.ne']

/-- Replace only the reading parameters at a site. -/
def install (a : Report) (i : Site) : Site :=
  ⟨i.r, i.t, a.q, a.q, a.u, a.u, a.p, a.k⟩

theorem installed_summary (a : Report) (i : Site) : (a.install i).summary = a.summary i.s := rfl

theorem installed_raw (a : Report) (i : Site) (x : ℝ) :
    (a.install i).raw x = a.raw i.s (i.B x) := by
  simp only [Site.raw, Site.B, Site.s, Site.d, install, raw, summary, d, Raw.mk.injEq]
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, trivial⟩ <;> ring

end Report

/-- The two named restrictions apply to opposite sides. -/
structure Match (a b : Report) (s s' ε : ℝ) : Prop where
  left : a.Admissible ε
  right : b.Admissible ε
  times : a.times.Independent
  errors : b.errors.Independent
  same : a.summary s = b.summary s'
  coincide : s = s' → a = b
  separate : s ≠ s' → ¬a.errors.Independent ∧ ¬b.times.Independent

theorem Match.same_raw {a b : Report} {s s' ε : ℝ} (h : Match a b s s' ε) (B : ℝ) :
    a.raw s B = b.raw s' B := by
  simp only [Report.raw, h.same]

namespace Construction

/-- Choose odds p, r with sp = s'r. This uses an explicit positive scale,
so no limit, compactness assumption or uniform lower bound on s is needed. -/
private lemma small_odds {s s' b : ℝ} (hs : 0 < s) (ht : 0 < s') (hb : 0 < b) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧ p < b ∧ r < b ∧ s * p = s' * r ∧
      p ^ 2 + r ^ 2 < b * r := by
  let t := b * s / (2 * (s ^ 2 + s' ^ 2))
  let p := s' * t
  let r := s * t
  have t0 : 0 < t := by unfold t; positivity
  have p0 : 0 < p := mul_pos ht t0
  have r0 : 0 < r := mul_pos hs t0
  have id : p ^ 2 + r ^ 2 = b * r / 2 := by
    have den : 0 < s ^ 2 + s' ^ 2 := by positivity
    unfold p r t
    field_simp
    ring
  have small : p ^ 2 + r ^ 2 < b * r := by linarith only [id, mul_pos hb r0]
  refine ⟨p, r, p0, r0, ?_, ?_, ?_, small⟩
  · apply lt_of_mul_lt_mul_right _ r0.le
    nlinarith only [small, sq_nonneg (p - r), sq_nonneg p, sq_nonneg r]
  · apply lt_of_mul_lt_mul_right _ r0.le
    linarith only [small, sq_nonneg p]
  · unfold p r
    ring

/-- L is the normalized error product on the timing-independent side.
It is also the ratio of actual to independent discordance on the other. -/
def factor (p r : ℝ) : ℝ := (1 + r) ^ 2 / (1 + 2 * r + p ^ 2)

private lemma factor_bound {p r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (small : p ^ 2 + r ^ 2 < b * r) :
    0 < factor p r ∧ |factor p r - 1| < b * r := by
  have z : 0 < 1 + 2 * r + p ^ 2 := by positivity
  have eq : factor p r - 1 = (r ^ 2 - p ^ 2) / (1 + 2 * r + p ^ 2) := by
    rw [factor, div_sub_one z.ne']
    ring
  refine ⟨by unfold factor; positivity, ?_⟩
  rw [eq, abs_div, abs_of_pos z, div_lt_iff₀ z]
  have num : |r ^ 2 - p ^ 2| < b * r := by
    apply abs_lt.mpr
    constructor <;> linarith only [small, sq_nonneg p, sq_nonneg r]
  exact num.trans_le (le_mul_of_one_le_right (mul_pos hb hr).le
    (by linarith only [hr, sq_nonneg p]))

def gain (p : ℝ) : ℝ := (1 + p) / 4
def early (p : ℝ) : ℝ := p / (1 + p)

private lemma bounds {p b : ℝ} (hp : 0 < p) (hpb : p < b) (hcap : b ≤ 1 / 4) :
    1 / 4 < gain p ∧ gain p < 5 / 16 ∧ 0 < early p ∧ early p < b := by
  have ep : early p < p := by
    rw [early, div_lt_iff₀ (by positivity : 0 < 1 + p)]
    nlinarith only [pow_pos hp 2]
  refine ⟨?_, ?_, by unfold early; positivity, ep.trans hpb⟩ <;>
    unfold gain <;> linarith only [hp, hpb, hcap]

def first (p L : ℝ) : Report :=
  ⟨gain p, early p, 0, (gain p) ^ 2 * (L - 1) / 4⟩

def second (r L : ℝ) : Report :=
  ⟨gain r, early r, -(early r * (1 - early r) * (L - 1)), 0⟩

private lemma first_k (p L : ℝ) : (first p L).k = (gain p) ^ 2 * L := by
  simp only [Report.k, first]
  ring

private lemma second_k (r L : ℝ) : (second r L).k = (gain r) ^ 2 := by
  simp [Report.k, second]

/-- A common criterion for both tables. The gain cap gives marginal
error masses greater than 1/3. The smaller timing mass is early. -/
private lemma admissible {p b ε : ℝ} {a : Report}
    (hp : 0 < p) (hpb : p < b) (hcap : b ≤ 1 / 4) (hε : b ≤ ε)
    (hq : a.q = gain p) (hu : a.u = early p) (hk : 0 < a.k)
    (hτ : |a.τ| < b * a.u ^ 2) (hη : |a.η| < b * (1 / 3) ^ 2) :
    a.Admissible ε := by
  obtain ⟨q0, q1, u0, u1⟩ := bounds hp hpb hcap
  rw [← hq] at q0 q1
  rw [← hu] at u0 u1
  have hb := hp.trans hpb
  have ht : a.u ≤ 1 - a.u := by linarith only [u1, hcap]
  have em : (1 : ℝ) / 3 ≤ a.errors.h := by
    simp only [Report.errors]
    linarith only [q0]
  have en : (1 : ℝ) / 3 ≤ 1 - a.errors.h := by
    simp only [Report.errors]
    linarith only [q1]
  obtain ⟨err, floor⟩ := Table.near_of_shift (a := a.errors) (by norm_num) em en hb hcap hε hη
  refine ⟨q0, q1, u0, u1.trans_le hcap, u1.trans_le hε, hk,
    (Table.near_of_shift (a := a.times) u0 le_rfl ht hb hcap hε hτ).1, err, ?_⟩
  intro e f
  exact lt_of_eq_of_lt (by norm_num : (1 : ℝ) / 12 = 3 / 4 * (1 / 3) ^ 2) (floor e f)

/-- The first error shift is quadratic in the odds for fixed retentions. -/
private lemma first_valid {p r L b ε : ℝ}
    (hp : 0 < p) (hpb : p < b) (hrb : r < b) (hcap : b ≤ 1 / 4) (hε : b ≤ ε)
    (hL : 0 < L) (hδ : |L - 1| < b * r) :
    (first p L).Admissible ε := by
  have hb := hp.trans hpb
  obtain ⟨q0, q1, u0, _⟩ := bounds hp hpb hcap
  have g : 0 < gain p := lt_trans (by norm_num) q0
  refine admissible hp hpb hcap hε rfl rfl ?_ ?_ ?_
  · rw [first_k]
    exact mul_pos (pow_pos g 2) hL
  · simp only [first, abs_zero]
    positivity
  · simp only [first, abs_div, abs_mul, abs_of_pos (pow_pos g 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have small := hδ.trans_le (mul_le_of_le_one_right hb.le (by linarith only [hrb, hcap]))
    have g2 : (gain p) ^ 2 / 4 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith only [g, q1]
    calc
      _ < (gain p) ^ 2 * b / 4 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left small (pow_pos g 2)) (by norm_num)
      _ = b * ((gain p) ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 hb.le

/-- The second timing shift is small even relative to the joint early
product, because the factor error is smaller than b times the odds. -/
private lemma second_valid {r L b ε : ℝ} (hr : 0 < r) (hrb : r < b)
    (hcap : b ≤ 1 / 4) (hε : b ≤ ε) (hδ : |L - 1| < b * r) :
    (second r L).Admissible ε := by
  have hb := hr.trans hrb
  obtain ⟨q0, _, u0, u1⟩ := bounds hr hrb hcap
  have g : 0 < gain r := lt_trans (by norm_num) q0
  refine admissible hr hrb hcap hε rfl rfl ?_ ?_ ?_
  · rw [second_k]
    exact pow_pos g 2
  · have pos : 0 < early r * (1 - early r) :=
      mul_pos u0 (by linarith only [u1, hcap])
    have odds : r * (1 - early r) = early r := by
      unfold early
      field_simp
      ring
    simp only [second, abs_neg, abs_mul, abs_of_pos u0,
      abs_of_pos (by linarith only [u1, hcap] : 0 < 1 - early r)]
    calc
      _ < early r * (1 - early r) * (b * r) := mul_lt_mul_of_pos_left hδ pos
      _ = b * (early r) ^ 2 := by linear_combination b * early r * odds
  · simp only [second, abs_zero]
    positivity

private lemma first_summary {p : ℝ} (hp : 0 < p) (s L : ℝ) :
    (first p L).summary s =
    ⟨1/4, 1/4, s*p/4, s*p/4, L*(1+p^2)/16, L*(s*p)/8⟩ := by
  have h : 0 < 1 + p := by positivity
  rw [Report.summary, first_k]
  simp only [Report.d, Report.p, first, gain, early, Summary.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma second_summary {r : ℝ} (hr : 0 < r) (s' L : ℝ) :
    (second r L).summary s' =
    ⟨1/4, 1/4, s'*r/4, s'*r/4, ((1+r)^2-2*r*L)/16, L*(s'*r)/8⟩ := by
  have h : 0 < 1 + r := by positivity
  rw [Report.summary, second_k]
  simp only [Report.d, Report.p, second, gain, early, Summary.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma factor_identity {p r : ℝ} (hr : 0 < r) :
    factor p r * (1 + 2 * r + p ^ 2) = (1 + r) ^ 2 :=
  div_mul_cancel₀ _ (by positivity)

private lemma matching {s s' p r : ℝ} (hp : 0 < p) (hr : 0 < r) (same : s * p = s' * r) :
    (first p (factor p r)).summary s = (second r (factor p r)).summary s' := by
  rw [first_summary hp, second_summary hr, same]
  have eq : factor p r * (1 + p ^ 2) = (1 + r) ^ 2 - 2 * r * factor p r := by
    linear_combination factor_identity (p := p) hr
  rw [eq]

private lemma coincide {s s' p r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (same : s * p = s' * r) (eq : s = s') :
    first p (factor p r) = second r (factor p r) := by
  rw [← eq] at same
  have pr := mul_left_cancel₀ hs.ne' same
  subst p
  have L : factor r r = 1 := by
    rw [factor, div_eq_iff (by positivity : 1 + 2 * r + r ^ 2 ≠ 0)]
    ring
  simp [L, first, second]

private lemma separate {s s' p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (same : s * p = s' * r) (ne : s ≠ s') :
    ¬(first p (factor p r)).errors.Independent ∧ ¬(second r (factor p r)).times.Independent := by
  have L : factor p r ≠ 1 := by
    intro eq
    have id := factor_identity (p := p) hr
    rw [eq] at id
    have pr : p = r := by
      apply mul_left_cancel₀ (add_pos hp hr).ne'
      linarith only [id]
    rw [pr] at same
    exact ne (mul_right_cancel₀ hr.ne' same)
  have nonzero := sub_ne_zero.mpr L
  have gp : 0 < gain p := by unfold gain; positivity
  have er : 0 < early r := by unfold early; positivity
  have nr : 0 < 1 - early r := sub_pos.mpr (by
    rw [early, div_lt_iff₀ (by positivity : 0 < 1 + r)]
    linarith)
  rw [Table.independent_iff, Table.independent_iff]
  exact ⟨div_ne_zero (mul_ne_zero (pow_pos gp 2).ne' nonzero) (by norm_num),
    neg_ne_zero.mpr (mul_ne_zero (mul_pos er nr).ne' nonzero)⟩

end Construction

open Construction in
/-- Construct exactly matching local summaries for any two positive retentions
at any positive tolerance. For equal retentions both tables coincide.
The upper physical bounds on s, s' and the value of B are unnecessary
for this local algebra. -/
theorem local_extension {s s' ε : ℝ} (hs : 0 < s) (ht : 0 < s') (hε : 0 < ε) :
    ∃ a b : Report, Match a b s s' ε := by
  let cap := min ε (1 / 4)
  have hc : 0 < cap := lt_min hε (by norm_num)
  have hcε : cap ≤ ε := min_le_left _ _
  have hc1 : cap ≤ 1 / 4 := min_le_right _ _
  obtain ⟨p, r, hp, hr, hpb, hrb, same, small⟩ := small_odds hs ht hc
  obtain ⟨positive, close⟩ := factor_bound hr hc small
  exact ⟨first p (factor p r), second r (factor p r),
    first_valid hp hpb hrb hc1 hcε positive close, second_valid hr hrb hc1 hcε close,
    (Table.independent_iff _).mpr rfl, (Table.independent_iff _).mpr rfl,
    matching hp hr same, coincide hs hr same, separate hp hr same⟩

/-! ## Transfer to the two physical sites of the moment model -/

/-- Only the physical coordinates of the input sites are used. -/
structure StrictSite (i : Site) : Prop where
  r0 : 0 < i.r
  r1 : i.r < 1
  t0 : 0 < i.t
  t1 : i.t < 1

structure StrictModel (m : Model) : Prop where
  x0 : 0 < m.x
  x1 : m.x < 1
  a : StrictSite m.a
  b : StrictSite m.b

theorem StrictSite.retention {i : Site} (h : StrictSite i) : 0 < i.s :=
  mul_pos (sub_pos.mpr h.t1) (sub_pos.mpr h.r1)

theorem Report.installed_bounds {a : Report} {i : Site} {ε : ℝ}
    (h : a.Admissible ε) (hi : StrictSite i) : (a.install i).Bounds := by
  have q0 : 0 < a.q := lt_trans (by norm_num) h.q0
  have u1 : a.u < 1 := h.u1.trans (by norm_num)
  have p0 : 0 < a.p := by
    rw [← a.time_cells.1]
    exact (h.timeNear true true).2.1
  exact ⟨hi.r0, hi.r1, hi.t0, hi.t1, q0, q0, h.u0, u1, h.u0, u1, p0.le⟩

/-- Both sides have identical local raw moments whenever B is shared. -/
theorem Match.installed_raw {a b : Report} {i j : Site} {x y ε : ℝ}
    (h : Match a b i.s j.s ε) (hB : i.B x = j.B y) :
    (a.install i).raw x = (b.install j).raw y := by
  rw [Report.installed_raw, Report.installed_raw, hB, h.same_raw]

/-- At the very same summary the two named inverses recover the two
prescribed retentions. Both sites here have strict physical coordinates. -/
theorem Match.inverses {a b : Report} {i j : Site} {ε : ℝ}
    (h : Match a b i.s j.s ε) (hi : StrictSite i) (hj : StrictSite j) :
    (a.summary i.s).fromTiming = i.s ∧ (a.summary i.s).fromErrors = j.s := by
  constructor
  · exact Site.timing_inverse (Report.installed_bounds h.left hi)
      (a.timing_independent.mp h.times) h.left.k0.ne'
  · rw [h.same]
    exact Site.error_inverse (Report.installed_bounds h.right hj)
      (b.error_independent.mp h.errors)

/-- Even the weaker algebraic bounds from the inverse theorem exclude a
third retention under the disjunction at this summary. No symmetry of
the competing site's reports is required. -/
theorem Match.no_third {a b : Report} {i j k : Site} {ε : ℝ}
    (h : Match a b i.s j.s ε) (hi : StrictSite i) (hj : StrictSite j) (hk : k.Bounds)
    (mode : k.p = k.u₁ * k.u₂ ∨ k.k = k.q₁ * k.q₂) (obs : k.summary = a.summary i.s) :
    k.s = i.s ∨ k.s = j.s := by
  rcases mode with timing | errors
  · exact Or.inl (Site.timing_unique (Report.installed_bounds h.left hi) hk
      (a.timing_independent.mp h.times) timing h.left.k0.ne' obs.symm).symm
  · exact Or.inr (Site.error_unique (j := b.install j) hk
      (Report.installed_bounds h.right hj) errors
      (b.error_independent.mp h.errors) (obs.trans h.same))

def install_pair (m : Model) (a b : Report) : Model :=
  ⟨m.x, a.install m.a, b.install m.b⟩

theorem rates_preserved (m : Model) (a b : Report) :
    (install_pair m a b).x = m.x ∧
    (install_pair m a b).a.r = m.a.r ∧ (install_pair m a b).b.r = m.b.r ∧
    (install_pair m a b).a.t = m.a.t ∧ (install_pair m a b).b.t = m.b.t :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Extend any two strict physical vectors matching the three final
moments. The first vector has independent timings at both sites, the
second independent errors at both. All 15 measured moments agree. -/
theorem two_site_extension {m n : Model} {ε : ℝ} (hm : StrictModel m) (hn : StrictModel n)
    (h₂ : m.a.B m.x = n.a.B n.x) (h₃ : m.b.B m.x = n.b.B n.x)
    (hf : m.a.B m.x * m.b.B m.x + m.C = n.a.B n.x * n.b.B n.x + n.C)
    (hε : 0 < ε) :
    ∃ a b c d : Report, Match a c m.a.s n.a.s ε ∧ Match b d m.b.s n.b.s ε ∧
      (install_pair m a b).Bounds ∧ (install_pair n c d).Bounds ∧
      (install_pair m a b).measured = (install_pair n c d).measured := by
  obtain ⟨a, c, h⟩ := local_extension hm.a.retention hn.a.retention hε
  obtain ⟨b, d, k⟩ := local_extension hm.b.retention hn.b.retention hε
  refine ⟨a, b, c, d, h, k,
    ⟨hm.x0, hm.x1, Report.installed_bounds h.left hm.a, Report.installed_bounds k.left hm.b⟩,
    ⟨hn.x0, hn.x1, Report.installed_bounds h.right hn.a, Report.installed_bounds k.right hn.b⟩,
    ?_⟩
  simp only [Model.measured, install_pair, Prod.mk.injEq]
  exact ⟨h.installed_raw h₂, k.installed_raw h₃, hf⟩

end Paired.Extension
