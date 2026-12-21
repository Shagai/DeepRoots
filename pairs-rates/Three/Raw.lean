import Three.Moments

/-! Probability of the five signs. The reference source D and the source H
of a possible shared outsider block are fair signs. After conditioning
on these and the realized reference R, the two sites are independent.
The private active early source of a singleton outsider averages to zero.
The mixed moment keeps the same baseline and switch before and after.
-/

noncomputable section
namespace Three

def Site.source (i : Site) (shared : Bool) (D H : ℝ) : ℝ :=
  if i.mem then D else if shared then H else 0

def Site.m (i : Site) (D R : ℝ) : ℝ := (1 - i.t) * i.r * D + i.t * R

def Site.v (i : Site) (shared : Bool) (D H R : ℝ) : ℝ :=
  i.c * i.m D R + i.d * i.r * i.source shared D H

def Site.w (i : Site) (shared : Bool) (D H R : ℝ) : ℝ :=
  i.c + i.d * ((1 - i.t) * ((1 - i.r) + i.r * D * i.source shared D H) +
    i.t * R * i.r * i.source shared D H)

def Site.kernel (i : Site) (shared : Bool) (D H R f y : ℝ) : ℝ :=
  (1 + f * i.m D R + y * i.S * i.v shared D H R +
    f * y * i.S * i.w shared D H R) / 4

def given (p : World) (D H R f g y z : ℝ) : ℝ :=
  (1 + p.x * R * D) / 2 * p.a.kernel p.shared D H R f y * p.b.kernel p.shared D H R g z

def raw (p : World) (R f g y z : ℝ) : ℝ :=
  (given p 1 1 R f g y z + given p 1 (-1) R f g y z +
   given p (-1) 1 R f g y z + given p (-1) (-1) R f g y z) / 4

def mass (p : World) (r f g y z : Bool) : ℝ :=
  raw p (sgn r) (sgn f) (sgn g) (sgn y) (sgn z)

end Three
