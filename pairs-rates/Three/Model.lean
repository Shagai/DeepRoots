import Mathlib.Data.Real.Basic

/-!
# Three final signs, two possibly mistimed readings

A site has a switch probability `r` and a probability `t` of copying the
*realized* reference final. The oriented channel weights `c,d` give the
late and early contributions. `mem` means in the reference block and `neg`
records a reversed reading. The shared flag indicates one block for two
outsiders. Two unrelated outsiders each have a private source.
-/

noncomputable section
namespace Three

structure Site where
  r : ℝ
  t : ℝ
  c : ℝ
  d : ℝ
  mem : Bool
  neg : Bool

structure World where
  x : ℝ
  a : Site
  b : Site
  shared : Bool

structure Site.Valid (i : Site) : Prop where
  r0 : 0 < i.r
  r1 : i.r < 1
  t0 : 0 ≤ i.t
  t1 : i.t < 1
  c0 : 0 ≤ i.c
  d0 : 0 < i.d
  cap : i.c + i.d ≤ 1

structure World.Valid (p : World) : Prop where
  x0 : 0 < p.x
  x1 : p.x < 1
  va : p.a.Valid
  vb : p.b.Valid
  one : p.a.t = 0 ∨ p.b.t = 0
  outside : p.shared = true → p.a.mem = false ∧ p.b.mem = false

def Site.B (i : Site) (x : ℝ) : ℝ := i.t + (1 - i.t) * x * i.r
def Site.ret (i : Site) : ℝ := (1 - i.t) * (1 - i.r)
def Site.alpha (i : Site) : ℝ := if i.mem then i.c + i.d else i.c
def Site.rho (i : Site) : ℝ :=
  if i.mem then i.d * i.t / (1 - i.t) else i.d * i.ret

def World.k (p : World) : ℝ :=
  (1 - p.a.t) * (1 - p.b.t) * p.a.r * p.b.r +
    p.a.t * p.x * p.b.r + p.b.t * p.x * p.a.r

structure Site.Same (i j : Site) : Prop where
  mem : i.mem = j.mem
  neg : i.neg = j.neg
  alpha : i.alpha = j.alpha
  rho : i.rho = j.rho

structure World.Physical (p q : World) : Prop where
  x : p.x = q.x
  ra : p.a.r = q.a.r
  rb : p.b.r = q.b.r
  ta : p.a.t = q.a.t
  tb : p.b.t = q.b.t

/-- Intermediate relation. The shared case includes the result of a
fourth-order inverse. This relation is NOT the observation predicate. -/
structure World.Same (p q : World) : Prop where
  ba : p.a.B p.x = q.a.B q.x
  bb : p.b.B p.x = q.b.B q.x
  k : p.k = q.k
  sa : p.a.Same q.a
  sb : p.b.Same q.b
  shared : p.shared = q.shared
  pinned : p.shared = true → p.Physical q

def Criterion (p : World) : Prop :=
  p.shared = true ∨
  (p.a.mem = true ∧ p.b.mem = true ∧ p.a.t = 0 ∧ p.b.t = 0) ∨
  (p.a.mem = true ∧ p.b.mem = false ∧ 0 < p.a.t ∧ p.a.c = 0 ∧ p.b.c + p.b.d = 1) ∨
  (p.a.mem = false ∧ p.b.mem = true ∧ 0 < p.b.t ∧ p.b.c = 0 ∧ p.a.c + p.a.d = 1) ∨
  (p.a.mem = false ∧ p.b.mem = false ∧ p.a.c + p.a.d = 1 ∧ p.b.c + p.b.d = 1)

end Three
