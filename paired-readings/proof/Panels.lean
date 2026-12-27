import Paired
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Panel probabilities by conditioning on the realized reference, source and
selected signs. A true sign bit denotes +1. A true timing bit means early.
Unobserved iid fair baselines and the local fair source are summed analytically.
-/
noncomputable section
namespace Paired.Panels

def sign (b : Bool) : ℝ := if b then 1 else -1

def same (b c : Bool) : ℝ := (1 + sign b * sign c) / 2

theorem same_bit (b c : Bool) : same b c = if b = c then 1 else 0 := by
  cases b <;> cases c <;> norm_num [same, sign]

/-- The reference either takes its block sign, or a private fair baseline. -/
def source (x : ℝ) (r d : Bool) : ℝ := x * same r d / 2 + (1 - x) / 4

/-- One final conditional on the realized reference and its block sign. -/
def finalGiven (i : Site) (r d f : Bool) : ℝ :=
  i.t * same f r + (1-i.t) * (i.r * same f d + (1-i.r) / 2)

/-- Two finals. Their copy switches are independent and use the same r. -/
def finals (m : Model) (r f g : Bool) : ℝ :=
  source m.x r true * finalGiven m.a r true f * finalGiven m.b r true g
  + source m.x r false * finalGiven m.a r false f * finalGiven m.b r false g

/-- Joint mass of (R,F,X) = (r,f,h). On copying, X is fair independent
of R. Otherwise activation uses D for F and a fair outsider source for X.
Inactivity reuses one fair baseline for F and X. -/
def latent (i : Site) (x : ℝ) (r f h : Bool) : ℝ :=
  i.t * same f r / 4 + (1-i.t) *
    (i.r * source x r f / 2 + (1-i.r) * same h f / 4)

/-- Joint error mass. An observed sign times its selected value determines
the required error sign. -/
def err (i : Site) (u v : ℝ) : ℝ :=
  (1 + i.q₁ * u + i.q₂ * v + i.k * u * v) / 4

def time (i : Site) (a b : Bool) : ℝ :=
  if a then (if b then i.p else i.u₁-i.p)
  else (if b then i.u₂-i.p else 1-i.u₁-i.u₂+i.p)

def reports (i : Site) (f h y z : Bool) : ℝ :=
  time i true true * err i (sign y * sign h) (sign z * sign h)
  + time i true false * err i (sign y * sign h) (sign z * sign f)
  + time i false true * err i (sign y * sign f) (sign z * sign h)
  + time i false false * err i (sign y * sign f) (sign z * sign f)

/-- The local table. The common f and h are selected separately for each report. -/
def site (i : Site) (x : ℝ) (r f y z : Bool) : ℝ :=
  latent i x r f true * reports i f true y z + latent i x r f false * reports i f false y z

abbrev Last := Bool → Bool → Bool → ℝ
abbrev Here := Bool → Bool → Bool → Bool → ℝ
abbrev Law := Last × Here × Here

def observe (m : Model) : Law := (finals m, site m.a m.x, site m.b m.x)

def even3 (a b c : ℝ) (r f g : Bool) : ℝ :=
  (1 + a * sign r * sign f + b * sign r * sign g + c * sign f * sign g) / 8

def even4 (a : Raw) (r f y z : Bool) : ℝ :=
  (1 + a.B * sign r * sign f + a.L₁ * sign r * sign y + a.L₂ * sign r * sign z
    + a.H₁ * sign f * sign y + a.H₂ * sign f * sign z + a.J * sign y * sign z
    + a.K * sign r * sign f * sign y * sign z) / 16

theorem expand_final (m : Model) :
    finals m = even3 (m.a.B m.x) (m.b.B m.x) (m.a.B m.x * m.b.B m.x + m.C) := by
  funext r f g
  cases r <;> simp only [finals, source, same, finalGiven, even3, Site.B, Model.C,
    sign, Bool.false_eq_true, if_false, if_true] <;> ring

theorem expand_latent (i : Site) (x : ℝ) (r f h : Bool) :
    latent i x r f h = (1 + i.B x * sign r * sign f + i.s * sign f * sign h) / 8 := by
  unfold latent source same Site.B Site.s
  ring

set_option maxHeartbeats 1200000 in
theorem expand_site (i : Site) (x : ℝ) :
    site i x = even4 (i.raw x) := by
  funext r f y z
  rw [site, expand_latent, expand_latent]
  cases f <;> simp only [reports, time, err, even4, Site.raw, Site.d, sign,
    Bool.false_eq_true, if_false, if_true] <;> ring

def encode (z : Raw × Raw × ℝ) : Law :=
  (even3 z.1.B z.2.1.B z.2.2, even4 z.1, even4 z.2.1)

theorem factor (m : Model) : observe m = encode m.measured := by
  rw [observe, expand_final, expand_site, expand_site]
  rfl

def sum3 (p : Last) : ℝ :=
  p false false false + p false false true + p false true false + p false true true +
    p true false false + p true false true + p true true false + p true true true

def sum4 (p : Here) : ℝ := sum3 (p false) + sum3 (p true)

def statistic (p : Here) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  sum4 fun a b c d => p a b c d * f (sign a) (sign b) (sign c) (sign d)

def extract (p : Here) : Raw :=
  ⟨statistic p (fun a b _ _ => a*b),
   statistic p (fun a _ c _ => a*c),
   statistic p (fun a _ _ d => a*d),
   statistic p (fun _ b c _ => b*c),
   statistic p (fun _ b _ d => b*d),
   statistic p (fun _ _ c d => c*d),
   statistic p (fun a b c d => a*b*c*d)⟩

def read (law : Law) : Raw × Raw × ℝ :=
  (extract law.2.1, extract law.2.2, sum3 fun r f g => law.1 r f g * sign f * sign g)

set_option maxHeartbeats 2000000 in
theorem read_site (a : Raw) : extract (even4 a) = a := by
  cases a
  simp only [extract, Raw.mk.injEq, statistic, sum4, sum3, even4, sign,
    Bool.false_eq_true, if_false, if_true]
  repeat' apply And.intro
  all_goals ring

theorem read_encoded (z : Raw × Raw × ℝ) : read (encode z) = z := by
  obtain ⟨a,b,c⟩ := z
  simp only [read, encode, read_site, Prod.mk.injEq, true_and, sum3, even3, sign,
    Bool.false_eq_true, if_false, if_true]
  ring

theorem read_observe (m : Model) : read (observe m) = m.measured := by
  rw [factor, read_encoded]

theorem same_law (m n : Model) : observe m = observe n ↔ m.measured = n.measured := by
  constructor
  · intro h
    rw [← read_observe m, ← read_observe n, h]
  · intro h
    rw [factor, factor, h]

theorem recovery {m n : Model} (hm : m.Bounds) (hn : n.Bounds)
    (a : m.a.Common n.a) (b : m.b.Common n.b) (h : observe m = observe n) :
    m.x = n.x ∧ m.a.r = n.a.r ∧ m.b.r = n.b.r ∧ m.a.t = n.a.t ∧ m.b.t = n.b.t :=
  Model.rates_unique hm hn a b ((same_law m n).mp h)

theorem sum_last (a b c : ℝ) : sum3 (even3 a b c) = 1 := by
  simp only [sum3, even3, sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem sum_here (a : Raw) : sum4 (even4 a) = 1 := by
  simp only [sum4, sum3, even4, sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem normalized (m : Model) : sum3 (observe m).1 = 1 ∧
    sum4 (observe m).2.1 = 1 ∧ sum4 (observe m).2.2 = 1 := by
  rw [factor]
  exact ⟨sum_last .., sum_here .., sum_here ..⟩

/-- The two timing bits may be exactly the same or opposite. -/
structure Channel (i : Site) : Prop where
  times : ∀ u v, 0 ≤ time i u v
  errors : ∀ u v, 0 < err i (sign u) (sign v)

theorem time_sum (i : Site) :
    time i true true + time i true false + time i false true + time i false false = 1 := by
  simp only [time, Bool.false_eq_true, if_false, if_true]
  ring

lemma multiply_sign (y h : Bool) : sign y * sign h = sign (y == h) := by
  cases y <;> cases h <;> norm_num [sign]

theorem error_sum (i : Site) : err i 1 1 + err i 1 (-1) + err i (-1) 1 + err i (-1) (-1) = 1 := by
  unfold err
  ring

theorem report_sum (i : Site) (f h : Bool) :
    reports i f h true true + reports i f h true false +
    reports i f h false true + reports i f h false false = 1 := by
  simp only [reports, time, err, sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem same_nonneg (b c : Bool) : 0 ≤ same b c := by
  rw [same_bit]
  split <;> norm_num

theorem source_pos {x : ℝ} (a : 0 < x) (b : x < 1) (r d : Bool) : 0 < source x r d := by
  have := same_nonneg r d
  have p := sub_pos.mpr b
  unfold source
  positivity

theorem final_pos {i : Site} (a : i.Bounds) (r d f : Bool) : 0 < finalGiven i r d f := by
  have p := sub_pos.mpr a.t1
  have q := sub_pos.mpr a.r1
  have s := same_nonneg f r
  have z := same_nonneg f d
  have t := a.t0
  have u := a.r0
  unfold finalGiven
  positivity

theorem finals_pos {m : Model} (a : m.Bounds) (r f g : Bool) : 0 < finals m r f g := by
  unfold finals
  exact add_pos
    (mul_pos (mul_pos (source_pos a.x0 a.x1 ..) (final_pos a.a ..)) (final_pos a.b ..))
    (mul_pos (mul_pos (source_pos a.x0 a.x1 ..) (final_pos a.a ..)) (final_pos a.b ..))

theorem latent_pos {i : Site} {x : ℝ} (a : i.Bounds) (b : 0 < x) (c : x < 1)
    (r f h : Bool) : 0 < latent i x r f h := by
  have p := sub_pos.mpr a.t1
  have q := sub_pos.mpr a.r1
  have z := same_nonneg h f
  have s := same_nonneg f r
  have o := source_pos b c r f
  have t := a.t0
  have u := a.r0
  unfold latent
  positivity

lemma weighted_pos {a b c d e f g h : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (d0 : 0 ≤ d) (sum : a+b+c+d = 1) (e0 : 0 < e) (f0 : 0 < f)
    (g0 : 0 < g) (h0 : 0 < h) : 0 < a*e+b*f+c*g+d*h := by
  have S : 0 < a+b+c+d := by rw [sum]; exact zero_lt_one
  have O : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d := by
    by_contra! hn
    linarith [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  rcases O with ht|ht|ht|ht <;> positivity

lemma reports_pos {i : Site} (c : Channel i) (f h y z : Bool) : 0 < reports i f h y z := by
  unfold reports
  apply weighted_pos (c.times ..) (c.times ..) (c.times ..) (c.times ..) (time_sum i)
  all_goals rw [multiply_sign, multiply_sign]; exact c.errors _ _

theorem site_pos {i : Site} {x : ℝ} (a : i.Bounds) (b : 0 < x) (c : x < 1)
    (hi : Channel i) (r f y z : Bool) : 0 < site i x r f y z := by
  unfold site
  exact add_pos (mul_pos (latent_pos a b c ..) (reports_pos hi ..))
    (mul_pos (latent_pos a b c ..) (reports_pos hi ..))

def Positive (p : Law) : Prop :=
  (∀ r f g, 0 < p.1 r f g) ∧ (∀ r f y z, 0 < p.2.1 r f y z) ∧
    ∀ r f y z, 0 < p.2.2 r f y z

theorem positive {m : Model} (h : m.Bounds) (a : Channel m.a) (b : Channel m.b) :
    Positive (observe m) :=
  ⟨finals_pos h, site_pos h.a h.x0 h.x1 a, site_pos h.b h.x0 h.x1 b⟩

end Paired.Panels
