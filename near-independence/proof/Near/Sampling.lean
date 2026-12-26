import Near.Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From the sampling experiment to all 32 labelled cells

We branch on the primitive choices, using signs in their original coordinates.
The reference block sign `D` and the shared outsider sign `H` are independent
and fair. Both sites may copy the **same realized** reference `R`. We condition
on the two error signs together, so multiplication of site masses uses only
the independence of the switches, baselines, copies and timing choices.

The expansion first averages the joint error table, then the shared outsider
sign and finally the reference block sign. The result depends on the eleven
entries of `Match` alone. `experiment_eq` proves this sufficiency statement,
`experiment_sum` proves normalization, and `experiment_floor` propagates
a common lower bound on the four error probabilities to every observed cell.
-/

noncomputable section

namespace Near
namespace Sampling

def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The equality indicator on signs. -/
def agree (s t : ℝ) : ℝ := (1 + s * t) / 2

/-- A binary choice, with probability `p` of the second alternative. -/
def mix (p a b : ℝ) : ℝ := (1 - p) * a + p * b

/-- Probability of the observed final and reading given the actual final
`F`, early sign `X`, and error multiplier `e`. -/
def observe (i : Site) (f y e F X : ℝ) : ℝ :=
  agree F f * mix i.early (agree (e * F) y) (agree (e * X) y)

/-- A copy replaces only the final sign, even if the timing selects `X`. -/
def transfer (i : Site) (R f y e pre X : ℝ) : ℝ :=
  mix i.copy (observe i f y e pre X) (observe i f y e R X)

/-- Inactivity uses one fair baseline twice. Activity gives pre-copy sign `D`
and early sign `H`. -/
def siteMass (i : Site) (D H R f y e : ℝ) : ℝ :=
  let atSite := transfer i R f y e
  mix i.r ((atSite 1 1 + atSite (-1) (-1)) / 2) (atSite D H)

/-- One exogenous draw from the joint error table. -/
def joint (m : Model) (u v : ℝ → ℝ) : ℝ :=
  m.error 1 1 * u 1 * v 1 + m.error 1 (-1) * u 1 * v (-1) +
    m.error (-1) 1 * u (-1) * v 1 + m.error (-1) (-1) * u (-1) * v (-1)

/-- The reference uses an independent fair baseline when its switch is off. -/
def refMass (m : Model) (D R : ℝ) : ℝ :=
  mix m.x ((agree 1 R + agree (-1) R) / 2) (agree D R)

/-- Conditional cell mass given the two block signs. -/
def given (m : Model) (D H R f g y z : ℝ) : ℝ :=
  refMass m D R * joint m (siteMass m.a D H R f y) (siteMass m.b D H R g z)

end Sampling

open Sampling

/-- The probability of the labelled cell `(R,F₂,F₃,Y₂,Y₃)`, with `true`
representing +1. The outer average is over the two fair block signs. -/
def experiment (m : Model) (r f g y z : Bool) : ℝ :=
  let cell := fun D H => given m D H (sgn r) (sgn f) (sgn g) (sgn y) (sgn z)
  (cell 1 1 + cell 1 (-1) + cell (-1) 1 + cell (-1) (-1)) / 4

namespace Sampling

variable {m : Model} {i : Site} {D R : ℝ}

lemma sgn_sq (u : Bool) : sgn u * sgn u = 1 := by
  cases u <;> norm_num [sgn]

lemma agree_sign (u v : Bool) : agree (sgn u) (sgn v) = if u = v then 1 else 0 := by
  cases u <;> cases v <;> norm_num [sgn, agree]

/-- Conditional final mean given the reference block and realized reference. -/
def mean (i : Site) (D R : ℝ) : ℝ := i.copy * R + i.g * i.r * D

/-- The same mean conditional on the site being active. -/
def active (i : Site) (D R : ℝ) : ℝ := i.copy * R + i.g * D

/-- Twice the probability of a particular final sign. -/
def finalPart (i : Site) (D R f : ℝ) : ℝ := 1 + f * mean i D R

/-- Twice the expectation of the pre-error reading times the final indicator. -/
def reading (i : Site) (D H R f : ℝ) : ℝ :=
  (1 - i.early) * (f + mean i D R) +
    i.early * (i.r * H * (1 + f * active i D R) + (1 - i.r) * i.g * f)

lemma observe_eq (i : Site) (f y e F X : ℝ) (hF : F * F = 1) :
    observe i f y e F X =
      (1 + f * F + y * e * ((1 - i.early) * (f + F) + i.early * X * (1 + f * F))) / 4 := by
  unfold observe mix agree
  linear_combination (y * e * (1 - i.early) * f / 4) * hF

lemma siteMass_eq (i : Site) (hD : D * D = 1) (hR : R * R = 1) (H f y e : ℝ) :
    siteMass i D H R f y e =
      (finalPart i D R f + y * e * reading i D H R f) / 4 := by
  have obs := observe_eq i f y e
  simp only [siteMass, transfer, obs 1 _ (one_mul 1), obs (-1) _ (by ring),
    obs D _ hD, obs R _ hR, mix, reading, finalPart, mean, active, Site.copy]
  ring

/-- The marginal gain absorbs the timing denominator. The coefficient of `H`
must be retained until after the two site contributions are multiplied. -/
def ordinary (i : Site) (D R f : ℝ) : ℝ := i.A * f + i.c * mean i D R

def shared (i : Site) (D R f : ℝ) : ℝ := i.d * i.r * (1 + f * active i D R)

lemma gain_reading (hi : i.Valid) (D H R f : ℝ) :
    i.gain * reading i D H R f = ordinary i D R f + H * shared i D R f := by
  have hn : i.gain ≠ 0 := (add_pos hi.c0 hi.d0).ne'
  have he : i.gain * i.early = i.d := mul_div_cancel₀ _ hn
  have hl : i.gain * (1 - i.early) = i.c := by
    rw [mul_sub, mul_one, he, Site.gain, add_sub_cancel_right]
  rw [reading, mul_add i.gain, ← mul_assoc, hl, ← mul_assoc i.gain, he]
  unfold ordinary shared Site.A
  ring

lemma joint_eq (m : Model) (a b c d y z : ℝ) :
    joint m (fun e => (a + y * e * b) / 4) (fun e => (c + z * e * d) / 4) =
      (a * c + y * (m.a.gain * b) * c + z * a * (m.b.gain * d) +
        y * z * m.lam * (m.a.gain * b) * (m.b.gain * d)) / 16 := by
  unfold joint Model.error
  ring

lemma ref_eq (m : Model) (D R : ℝ) : refMass m D R = (1 + m.x * R * D) / 2 := by
  unfold refMass mix agree
  ring

/-- Unscaled contribution after averaging over the shared outsider sign.
Its linear terms vanish, but its square leaves the term with coefficient `M`. -/
def kernel (m : Model) (D R f g y z : ℝ) : ℝ :=
  finalPart m.a D R f * finalPart m.b D R g +
  y * (ordinary m.a D R f * finalPart m.b D R g) +
  z * (finalPart m.a D R f * ordinary m.b D R g) +
  (y * z * m.lam) * (ordinary m.a D R f * ordinary m.b D R g +
    m.M * ((1 + f * active m.a D R) * (1 + g * active m.b D R)))

lemma given_sum (hm : m.Valid) (hD : D * D = 1) (hR : R * R = 1) (f g y z : ℝ) :
    given m D 1 R f g y z + given m D (-1) R f g y z =
      (1 + m.x * R * D) * kernel m D R f g y z / 16 := by
  have e (j : Site) (H v w : ℝ) := funext (siteMass_eq j hD hR H v w)
  simp only [given, ref_eq, e, joint_eq, gain_reading hm.left, gain_reading hm.right]
  unfold kernel shared Model.M
  ring

/-- Average over the reference block sign for a fixed realized reference. -/
def avg (x R : ℝ) (u : ℝ → ℝ) : ℝ := ((1 + x * R) * u 1 + (1 - x * R) * u (-1)) / 2

lemma avg_add_mul (x R c : ℝ) (u v : ℝ → ℝ) :
    avg x R (fun D => u D + c * v D) = avg x R u + c * avg x R v := by
  unfold avg
  ring

/-- Expectation of a product of affine functions from the first moments
`p,q` and the product moment `t` of their arguments. -/
def bilinear (a b c d p q t : ℝ) : ℝ := a * c + b * c * p + a * d * q + b * d * t

lemma avg_affine (x R a b c d : ℝ) (u v : ℝ → ℝ) :
    avg x R (fun D => (a + b * u D) * (c + d * v D)) =
      bilinear a b c d (avg x R u) (avg x R v) (avg x R (fun D => u D * v D)) := by
  unfold avg bilinear
  ring

lemma avg_pair (x a b c d : ℝ) (hR : R * R = 1) :
    avg x R (fun D => (a * R + b * D) * (c * R + d * D)) =
      a * c + x * (a * d + b * c) + b * d := by
  unfold avg
  linear_combination (a * c + x * (a * d + b * c)) * hR

lemma avg_mean (m : Model) (hR : R * R = 1) (a b c d : ℝ) :
    avg m.x R (fun D => (a + b * mean m.a D R) * (c + d * mean m.b D R)) =
      bilinear a b c d (R * m.a.B m.x) (R * m.b.B m.x) m.k := by
  have site (i : Site) : avg m.x R (fun D => mean i D R) = R * i.B m.x := by
    unfold avg mean Site.B
    ring
  have pair : avg m.x R (fun D => mean m.a D R * mean m.b D R) = m.k := by
    unfold mean Model.k Site.B Model.C
    rw [avg_pair _ _ _ _ _ hR]
    ring
  rw [avg_affine _ _ _ _ _ _ (fun D => mean m.a D R) (fun D => mean m.b D R),
    site, site, pair]

lemma avg_active (m : Model) (hR : R * R = 1) (f g : ℝ) :
    avg m.x R (fun D => (1 + f * active m.a D R) * (1 + g * active m.b D R)) =
      bilinear 1 f 1 g (R * m.a.J m.x) (R * m.b.J m.x) m.Q := by
  have site (i : Site) : avg m.x R (fun D => active i D R) = R * i.J m.x := by
    unfold avg active Site.J
    ring
  have pair : avg m.x R (fun D => active m.a D R * active m.b D R) = m.Q := by
    unfold active Model.Q Site.copy
    rw [avg_pair _ _ _ _ _ hR]
    ring
  rw [avg_affine _ _ _ _ _ _ (fun D => active m.a D R) (fun D => active m.b D R),
    site, site, pair]

/-- Thirty-two times the probability, grouped by the reading signs. -/
def expanded (m : Model) (R f g y z : ℝ) : ℝ :=
  1 + R * f * m.a.B m.x + R * g * m.b.B m.x + f * g * m.k +
  y * (m.a.A * f * (1 + g * R * m.b.B m.x) + m.a.c * (R * m.a.B m.x + g * m.k)) +
  z * (m.b.A * g * (1 + f * R * m.a.B m.x) + m.b.c * (R * m.b.B m.x + f * m.k)) +
  y * z * (m.D0 + R * f * m.D2 + R * g * m.D3 + f * g * m.D23)

lemma avg_kernel (m : Model) (hR : R * R = 1) (f g y z : ℝ) :
    avg m.x R (fun D => kernel m D R f g y z) = expanded m R f g y z := by
  simp only [kernel, finalPart, ordinary, avg_add_mul, avg_mean m hR, avg_active m hR]
  unfold bilinear expanded Model.D0 Model.D2 Model.D3 Model.D23
  ring

lemma experiment_expanded (hm : m.Valid) (r f g y z : Bool) :
    experiment m r f g y z = expanded m (sgn r) (sgn f) (sgn g) (sgn y) (sgn z) / 32 := by
  rw [← avg_kernel m (sgn_sq r)]
  unfold experiment
  dsimp only
  rw [add_assoc (_ + _) _ _, given_sum hm (one_mul 1) (sgn_sq r),
    given_sum hm (show (-1 : ℝ) * (-1) = 1 by ring) (sgn_sq r), avg]
  ring

end Sampling

/-- Equality of the eleven quantities suffices for equality of every labelled
cell of the primitive experiment. -/
theorem experiment_eq {m n : Model} (hm : m.Valid) (hn : n.Valid) (e : Match m n) :
    ∀ r f g y z, experiment m r f g y z = experiment n r f g y z := by
  intro r f g y z
  rw [experiment_expanded hm, experiment_expanded hn]
  simp only [expanded, e.b2, e.b3, e.k, e.c2, e.c3, e.a2, e.a3, e.d0, e.d2, e.d3, e.d23]

/-- The labelled law is normalized. Summing out the reading signs first
exhibits the three final-sign moments. -/
theorem experiment_sum {m : Model} (hm : m.Valid) :
    ∑ r, ∑ f, ∑ g, ∑ y, ∑ z, experiment m r f g y z = 1 := by
  have readings (r f g : Bool) :
      ∑ y, ∑ z, experiment m r f g y z =
        (1 + sgn r * sgn f * m.a.B m.x + sgn r * sgn g * m.b.B m.x +
          sgn f * sgn g * m.k) / 8 := by
    simp only [Fintype.sum_bool, experiment_expanded hm, expanded, sgn, if_true,
      Bool.false_eq_true, if_false]
    ring
  simp only [readings]
  simp only [Fintype.sum_bool, sgn, if_true, Bool.false_eq_true, if_false]
  ring

namespace Sampling

variable {m : Model} {i : Site} {c : ℝ}

lemma mix_nonneg {p a b : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix p a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hq) ha) (mul_nonneg hp hb)

lemma agree_nonneg (u v : Bool) : 0 ≤ agree (sgn u) (sgn v) := by
  rw [agree_sign]
  split <;> norm_num

lemma siteMass_nonneg (hi : i.Valid) (d h r f y e : Bool) :
    0 ≤ siteMass i (sgn d) (sgn h) (sgn r) (sgn f) (sgn y) (sgn e) := by
  have pos : 0 < i.gain := add_pos hi.c0 hi.d0
  have early0 : 0 ≤ i.early := div_nonneg hi.d0.le pos.le
  have early1 : i.early ≤ 1 := (div_le_one pos).mpr (le_add_of_nonneg_left hi.c0.le)
  have read (x : Bool) : 0 ≤ agree (sgn e * sgn x) (sgn y) := by
    rw [show sgn e * sgn x = sgn (e == x) by cases e <;> cases x <;> norm_num [sgn]]
    exact agree_nonneg _ _
  have obs (u x : Bool) : 0 ≤ observe i (sgn f) (sgn y) (sgn e) (sgn u) (sgn x) :=
    mul_nonneg (agree_nonneg u f) (mix_nonneg early0 early1 (read u) (read x))
  have step (u x : Bool) :
      0 ≤ transfer i (sgn r) (sgn f) (sgn y) (sgn e) (sgn u) (sgn x) :=
    mix_nonneg (sub_nonneg.mpr hi.g1.le) (sub_le_self _ hi.g0.le) (obs u x) (obs r x)
  exact mix_nonneg hi.r0.le hi.r1.le
    (div_nonneg (add_nonneg (step true true) (step false false)) (by norm_num)) (step d h)

/-- Summing over both error signs leaves the final-sign probability.
The inactive, uncopied branch alone supplies the lower bound. -/
lemma siteMass_floor (hi : i.Valid) (d h r f y : Bool) :
    (1 - i.r) * i.g / 2 ≤
      siteMass i (sgn d) (sgn h) (sgn r) (sgn f) (sgn y) 1 +
      siteMass i (sgn d) (sgn h) (sgn r) (sgn f) (sgn y) (-1) := by
  have copy := mul_nonneg (sub_nonneg.mpr hi.g1.le) (agree_nonneg r f)
  have retain := mul_nonneg (mul_nonneg hi.g0.le hi.r0.le) (agree_nonneg d f)
  rw [siteMass_eq i (sgn_sq d) (sgn_sq r), siteMass_eq i (sgn_sq d) (sgn_sq r)]
  unfold agree at copy retain
  unfold finalPart mean Site.copy
  linear_combination copy + retain

/-- Replace each error probability by its lower bound before factoring. -/
lemma joint_floor {u v : ℝ → ℝ} (he : ∀ a b : Bool, c ≤ m.error (sgn a) (sgn b))
    (hu : ∀ a : Bool, 0 ≤ u (sgn a)) (hv : ∀ b : Bool, 0 ≤ v (sgn b)) :
    c * (u 1 + u (-1)) * (v 1 + v (-1)) ≤ joint m u v := by
  have h (a b : Bool) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (he a b) (hu a)) (hv b)
  calc
    _ = c * u 1 * v 1 + c * u 1 * v (-1) + c * u (-1) * v 1 + c * u (-1) * v (-1) := by
      ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add (h true true) (h true false))
      (h false true)) (h false false)

lemma given_floor (hm : m.Valid) (hc : 0 ≤ c)
    (he : ∀ a b : Bool, c ≤ m.error (sgn a) (sgn b)) (d h r f g y z : Bool) :
    refMass m (sgn d) (sgn r) * (c * ((1 - m.a.r) * m.a.g / 2) *
      ((1 - m.b.r) * m.b.g / 2)) ≤
    given m (sgn d) (sgn h) (sgn r) (sgn f) (sgn g) (sgn y) (sgn z) := by
  have ref : 0 ≤ refMass m (sgn d) (sgn r) :=
    mix_nonneg hm.x0.le hm.x1.le
      (div_nonneg (add_nonneg (agree_nonneg true r) (agree_nonneg false r)) (by norm_num))
      (agree_nonneg d r)
  have left := siteMass_nonneg hm.left d h r f y
  have right := siteMass_nonneg hm.right d h r g z
  have right0 := div_nonneg (mul_nonneg (sub_nonneg.mpr hm.right.r1.le) hm.right.g0.le)
    (show (0 : ℝ) ≤ 2 by norm_num)
  apply mul_le_mul_of_nonneg_left _ ref
  apply le_trans _ (joint_floor he left right)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (siteMass_floor hm.left d h r f y) hc)
    (siteMass_floor hm.right d h r g z) right0 (mul_nonneg hc (add_nonneg (left true) (left false)))

end Sampling

/-- A lower bound on every labelled cell, uniform in both timing choices.
Here `c` is a lower bound on the four masses of the joint error table. -/
theorem experiment_floor {m : Model} (hm : m.Valid) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ u v : Bool, c ≤ m.error (sgn u) (sgn v)) (r f g y z : Bool) :
    c * ((1 - m.a.r) * m.a.g) * ((1 - m.b.r) * m.b.g) / 8 ≤ experiment m r f g y z := by
  have bound (d h : Bool) := given_floor hm hc he d h r f g y z
  have total := add_le_add (add_le_add (add_le_add (bound true true) (bound true false))
    (bound false true)) (bound false false)
  refine le_trans ?_ (div_le_div_of_nonneg_right total (show (0 : ℝ) ≤ 4 by norm_num))
  apply le_of_eq
  simp only [ref_eq, show sgn true = 1 from rfl, show sgn false = -1 from rfl]
  ring

end Near
