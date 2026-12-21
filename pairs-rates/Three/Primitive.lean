import Three.Raw
import Three.Instrument

/-!
# Independent primitive experiment

This construction explicitly branches on the site switch, copy, timing
and reversal. The same baseline and switch are used in both periods.
When a source is private it is integrated at that site. The only global
average still needed is over the reference and a possible shared outsider
source. No conditional probabilities at zero-probability events are used.
-/

noncomputable section
namespace Three.Draw

def agree (s t : ℝ) : ℝ := (1 + s * t) / 2
def mix (p a b : ℝ) : ℝ := (1 - p) * a + p * b

def flip (z : Instrument) (s y : ℝ) : ℝ :=
  mix z.error (agree s y) (agree (-s) y)

def readout (z : Instrument) (final early y : ℝ) : ℝ :=
  mix z.early (flip z final y) (flip z early y)

def transfer (i : Site) (R f y base early : ℝ) : ℝ :=
  mix i.t (agree base f * readout i.channel base early y)
    (agree R f * readout i.channel R early y)

def localMass (i : Site) (shared : Bool) (D H R f y : ℝ) : ℝ :=
  let observation := transfer i R f y
  let inactive := (observation 1 1 + observation (-1) (-1)) / 2
  let active := if i.mem then observation D D else if shared then observation D H else
    (observation D 1 + observation D (-1)) / 2
  mix i.r inactive active

def refMass (p : World) (D R : ℝ) : ℝ :=
  mix p.x ((agree 1 R + agree (-1) R) / 2) (agree D R)

def both (p : World) (D H R f g y z : ℝ) : ℝ :=
  refMass p D R * localMass p.a p.shared D H R f y * localMass p.b p.shared D H R g z

def experiment (p : World) (r f g y z : Bool) : ℝ :=
  let conditional := fun D H ↦ both p D H (sgn r) (sgn f) (sgn g) (sgn y) (sgn z)
  (conditional 1 1 + conditional 1 (-1) + conditional (-1) 1 + conditional (-1) (-1)) / 4

variable {i : Site} {p : World} {x y a b : ℝ}

theorem agree_sign (u v : Bool) : agree (sgn u) (sgn v) = if u = v then 1 else 0 := by
  cases u <;> cases v <;> norm_num [sgn, agree]

lemma read_eq (hi : i.Valid) (f x y : ℝ) :
    readout i.channel f x y = (1 + y * i.S * (i.c * f + i.d * x)) / 2 := by
  have hn := (Site.total_pos hi).ne'
  simp only [readout, flip, mix, agree, Site.channel]
  field_simp
  ring

def simplified (i : Site) (R f y base early : ℝ) : ℝ :=
  mix i.t (agree base f * ((1 + y * i.S * (i.c * base + i.d * early)) / 2))
    (agree R f * ((1 + y * i.S * (i.c * R + i.d * early)) / 2))

lemma conditional (hi : i.Valid) (shared : Bool) (D H R f y : ℝ) :
    localMass i shared D H R f y =
      mix i.r ((simplified i R f y 1 1 + simplified i R f y (-1) (-1)) / 2)
        (simplified i R f y D (i.source shared D H)) := by
  unfold localMass
  simp only [transfer, read_eq hi, simplified, Site.source]
  cases i.mem <;> cases shared <;> simp only [ Bool.false_eq_true, if_true, if_false]
  unfold agree mix
  ring

lemma kernel_eq (hi : i.Valid) (shared : Bool) (d h r : Bool) (f y : ℝ) :
    localMass i shared (sgn d) (sgn h) (sgn r) f y =
      i.kernel shared (sgn d) (sgn h) (sgn r) f y := by
  rw [conditional hi]
  unfold Site.kernel Site.m Site.v Site.w
  unfold Site.m simplified agree mix
  cases d <;> cases r <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] <;> ring

lemma ref_eq (p : World) (D R : ℝ) : refMass p D R = (1 + p.x * R * D) / 2 := by
  unfold refMass mix agree
  ring

lemma given_eq (hp : p.Valid) (d h r : Bool) (f g y z : ℝ) :
    both p (sgn d) (sgn h) (sgn r) f g y z =
      given p (sgn d) (sgn h) (sgn r) f g y z := by
  rw [both, ref_eq, kernel_eq hp.va, kernel_eq hp.vb, given]

theorem experiment_eq (hp : p.Valid) : experiment p = mass p := by
  funext r f g y z
  have h (d h : Bool) := given_eq hp d h r (sgn f) (sgn g) (sgn y) (sgn z)
  unfold experiment mass raw
  dsimp only
  rw [show (-1 : ℝ) = sgn false from rfl, show (1 : ℝ) = sgn true from rfl]
  rw [h, h, h, h]

lemma mix_nn (hp : 0 ≤ x) (hq : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix x a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hq) ha) (mul_nonneg hp hb)

lemma avg_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (a + b) / 2 :=
  div_nonneg (add_nonneg ha hb) (by norm_num)

lemma agree_nn (u v : Bool) : 0 ≤ agree (sgn u) (sgn v) := by
  rw [agree_sign]
  split <;> norm_num

lemma flip_nn {z : Instrument} (hz : z.Valid) (s y : Bool) :
    0 ≤ flip z (sgn s) (sgn y) := by
  apply mix_nn hz.e0 hz.e1 (agree_nn s y)
  rw [show -sgn s = sgn (!s) by cases s <;> simp [sgn]]
  exact agree_nn _ _

lemma read_nn {z : Instrument} (hz : z.Valid) (f x y : Bool) :
    0 ≤ readout z (sgn f) (sgn x) (sgn y) :=
  mix_nn hz.u0.le hz.u1 (flip_nn hz f y) (flip_nn hz x y)

lemma local_nn (hi : i.Valid) (shared d h r f y : Bool) :
    0 ≤ localMass i shared (sgn d) (sgn h) (sgn r) (sgn f) (sgn y) := by
  have step (s x : Bool) : 0 ≤ transfer i (sgn r) (sgn f) (sgn y) (sgn s) (sgn x) :=
    mix_nn hi.t0 hi.t1.le (mul_nonneg (agree_nn s f) (read_nn (Site.valid_channel hi) s x y))
      (mul_nonneg (agree_nn r f) (read_nn (Site.valid_channel hi) r x y))
  apply mix_nn hi.r0.le hi.r1.le (avg_nn (step true true) (step false false))
  split
  · exact step d d
  · split
    · exact step d h
    · exact avg_nn (step d true) (step d false)

lemma both_nn (hp : p.Valid) (d h r f g y z : Bool) :
    0 ≤ both p (sgn d) (sgn h) (sgn r) (sgn f) (sgn g) (sgn y) (sgn z) := by
  have a : 0 ≤ refMass p (sgn d) (sgn r) :=
    mix_nn hp.x0.le hp.x1.le (avg_nn (agree_nn true r) (agree_nn false r)) (agree_nn d r)
  exact mul_nonneg (mul_nonneg a (local_nn hp.va p.shared d h r f y))
    (local_nn hp.vb p.shared d h r g z)

theorem nonnegative (hp : p.Valid) (r f g y z : Bool) : 0 ≤ mass p r f g y z := by
  rw [← experiment_eq hp]
  have h (d h : Bool) := both_nn hp d h r f g y z
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h true true) (h true false))
    (h false true)) (h false false)) (by norm_num)

end Three.Draw
