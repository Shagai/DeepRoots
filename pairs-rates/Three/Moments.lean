import Three.Model

/-! All even products on five signs, except the constant. R = F₁,
F = F₂, G = F₃, Y = Y₂, Z = Y₃. The entry `C` is RFGY or RFGZ. -/

noncomputable section
namespace Three

def sgn (z : Bool) : ℝ := if z then 1 else -1
def Site.S (i : Site) : ℝ := if i.neg then -1 else 1
def Site.lam (i : Site) : ℝ := if i.mem then i.rho else 0
def Site.U (i : Site) : ℝ := i.alpha + i.lam
def Site.V (i : Site) : ℝ := if i.mem then i.alpha - i.rho else i.alpha + i.rho
def Site.J (i : Site) (x : ℝ) : ℝ := (1 - i.t) * x + i.t

def Site.A (i : Site) (x : ℝ) : ℝ := i.S * (i.V + i.lam * i.B x)
def Site.L (i : Site) (x : ℝ) : ℝ := i.S * (i.U * i.B x - i.lam)
def Site.O (i : Site) (k h : ℝ) : ℝ := i.S * (i.U * k - i.lam * h)
def Site.C (i : Site) (k h : ℝ) : ℝ := i.S * (i.V * h + i.lam * k)

namespace World

def M (p : World) : ℝ := if p.shared then p.a.d * p.a.r * p.b.d * p.b.r else 0
def Q (p : World) : ℝ := 1 - (p.a.t + p.b.t) * (1 - p.x)

def YY (p : World) : ℝ :=
  p.a.S * p.b.S * (p.a.U * p.b.U * p.k - p.a.U * p.b.lam * p.a.B p.x -
    p.a.lam * p.b.U * p.b.B p.x + p.a.lam * p.b.lam + p.M)

def RaYY (p : World) : ℝ :=
  p.a.S * p.b.S * (p.a.V * p.b.U * p.b.B p.x - p.a.V * p.b.lam +
    p.a.lam * p.b.U * p.k - p.a.lam * p.b.lam * p.a.B p.x + p.M * p.a.J p.x)

def RbYY (p : World) : ℝ :=
  p.a.S * p.b.S * (p.b.V * p.a.U * p.a.B p.x - p.b.V * p.a.lam +
    p.b.lam * p.a.U * p.k - p.b.lam * p.a.lam * p.b.B p.x + p.M * p.b.J p.x)

def abYY (p : World) : ℝ :=
  p.a.S * p.b.S * (p.a.V * p.b.V + p.a.lam * p.b.V * p.a.B p.x +
    p.a.V * p.b.lam * p.b.B p.x + p.a.lam * p.b.lam * p.k + p.M * p.Q)

end World

structure PairEq (p q : World) : Prop where
  ba : p.a.B p.x = q.a.B q.x
  bb : p.b.B p.x = q.b.B q.x
  k : p.k = q.k
  aa : p.a.A p.x = q.a.A q.x
  ab : p.b.A p.x = q.b.A q.x
  la : p.a.L p.x = q.a.L q.x
  lb : p.b.L p.x = q.b.L q.x
  oa : p.a.O p.k (p.b.B p.x) = q.a.O q.k (q.b.B q.x)
  ob : p.b.O p.k (p.a.B p.x) = q.b.O q.k (q.a.B q.x)
  yy : p.YY = q.YY

structure EqualMoments (p q : World) : Prop extends PairEq p q where
  ca : p.a.C p.k (p.b.B p.x) = q.a.C q.k (q.b.B q.x)
  cb : p.b.C p.k (p.a.B p.x) = q.b.C q.k (q.a.B q.x)
  ra : p.RaYY = q.RaYY
  rb : p.RbYY = q.RbYY
  abyy : p.abYY = q.abYY

/-- Unscaled Walsh polynomial. Evaluation at 0 marginalizes that sign,
up to the global scale for the retained coordinates. -/
def poly (p : World) (r f g y z : ℝ) : ℝ :=
  1 + p.a.B p.x * r * f + p.b.B p.x * r * g + p.k * f * g +
  p.a.A p.x * f * y + p.b.A p.x * g * z +
  p.a.L p.x * r * y + p.b.L p.x * r * z +
  p.a.O p.k (p.b.B p.x) * g * y + p.b.O p.k (p.a.B p.x) * f * z +
  p.YY * y * z +
  p.a.C p.k (p.b.B p.x) * r * f * g * y + p.b.C p.k (p.a.B p.x) * r * f * g * z +
  p.RaYY * r * f * y * z + p.RbYY * r * g * y * z + p.abYY * f * g * y * z

end Three
