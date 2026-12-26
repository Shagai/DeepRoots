import Mathlib.Data.Real.Basic

/-!
# The shared-source experiment

Two outsiders may copy the realized reference. A reading is taken before
the final step, or from the final sign, and is then multiplied by an error
sign. We use positive error means. The site coordinates `c,d` are the late
and early weights, so their sum is the mean and their ratio determines the
timing. The two error signs have a single joint table independent of the
other choices.
-/

noncomputable section

namespace Near

structure Site where
  r : ℝ
  g : ℝ
  c : ℝ
  d : ℝ

def Site.gain (i : Site) : ℝ := i.c + i.d
def Site.early (i : Site) : ℝ := i.d / i.gain
def Site.copy (i : Site) : ℝ := 1 - i.g
def Site.B (i : Site) (x : ℝ) : ℝ := i.copy + x * i.g * i.r
def Site.J (i : Site) (x : ℝ) : ℝ := i.copy + x * i.g
def Site.A (i : Site) : ℝ := i.c + i.d * i.g * (1 - i.r)

structure Model where
  x : ℝ
  a : Site
  b : Site
  lam : ℝ

def Model.error (m : Model) (i j : ℝ) : ℝ :=
  (1 + i * m.a.gain + j * m.b.gain + i * j * m.lam * m.a.gain * m.b.gain) / 4

structure Site.Valid (i : Site) : Prop where
  r0 : 0 < i.r
  r1 : i.r < 1
  g0 : 0 < i.g
  g1 : i.g < 1
  c0 : 0 < i.c
  d0 : 0 < i.d
  gain0 : 1/6 ≤ i.gain
  gain1 : i.gain ≤ 1/3

/-- A sufficient open-channel subfamily for the construction. -/
structure Model.Valid (m : Model) : Prop where
  x0 : 0 < m.x
  x1 : m.x < 1
  left : m.a.Valid
  right : m.b.Valid
  lam0 : 0 < m.lam
  lam1 : m.lam ≤ 2

def Model.C (m : Model) : ℝ := (1 - m.x ^ 2) * m.a.g * m.b.g * m.a.r * m.b.r
def Model.k (m : Model) : ℝ := m.a.B m.x * m.b.B m.x + m.C
def Model.Q (m : Model) : ℝ :=
  1 - (1 - m.x) * (m.a.g + m.b.g - 2 * m.a.g * m.b.g)
def Model.M (m : Model) : ℝ := m.a.d * m.b.d * m.a.r * m.b.r

def Model.D0 (m : Model) : ℝ := m.lam * (m.a.c * m.b.c * m.k + m.M)
def Model.D2 (m : Model) : ℝ :=
  m.lam * (m.a.A * m.b.c * m.b.B m.x + m.M * m.a.J m.x)
def Model.D3 (m : Model) : ℝ :=
  m.lam * (m.b.A * m.a.c * m.a.B m.x + m.M * m.b.J m.x)
def Model.D23 (m : Model) : ℝ := m.lam * (m.a.A * m.b.A + m.M * m.Q)

/-- The eleven equalities used in the cell expansion. -/
structure Match (m n : Model) : Prop where
  b2 : m.a.B m.x = n.a.B n.x
  b3 : m.b.B m.x = n.b.B n.x
  k : m.k = n.k
  c2 : m.a.c = n.a.c
  c3 : m.b.c = n.b.c
  a2 : m.a.A = n.a.A
  a3 : m.b.A = n.b.A
  d0 : m.D0 = n.D0
  d2 : m.D2 = n.D2
  d3 : m.D3 = n.D3
  d23 : m.D23 = n.D23

end Near
