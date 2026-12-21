import Three.Raw
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Coordinate weights give literal marginals and product expectations.
On a fair sign the constant weight integrates to one, and the signed
weight extracts a coefficient. Each of the five steps below is linear. -/

noncomputable section
namespace Three

abbrev Law := Bool → Bool → Bool → Bool → Bool → ℝ
abbrev Test := ℝ × ℝ

def weight (t : Test) (e : Bool) : ℝ := t.1 + t.2 * sgn e
def weigh (t : Test) (g : Bool → ℝ) : ℝ := weight t true * g true + weight t false * g false

def measure (m : Law) (r f g y z : Test) : ℝ :=
  weigh r fun a ↦ weigh f fun b ↦ weigh g fun c ↦
    weigh y fun d ↦ weigh z fun e ↦ m a b c d e

def unitT : Test := (1, 0)
def signT : Test := (0, 1)
def select : Option Bool → Test
  | none => unitT
  | some e => (1 / 2, sgn e / 2)

lemma weights (i j : Bool) : weight unitT i = 1 ∧ weight signT i = sgn i ∧
    weight (select (some j)) i = if i = j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [weight, sgn, select, unitT, signT]

def marginal (m : Law) (r f g y z : Option Bool) : ℝ :=
  measure m (select r) (select f) (select g) (select y) (select z)

def width (u : Option Bool) : ℕ := if u.isSome then 1 else 0

def ThroughThree (m n : Law) : Prop :=
  ∀ r f g y z : Option Bool, width r + width f + width g + width y + width z ≤ 3 →
    marginal m r f g y z = marginal n r f g y z

def tensor (p : World) (r f g y z : Test) : ℝ :=
  1 * (r.1 * f.1 * g.1 * y.1 * z.1) +
  p.a.B p.x * (r.2 * f.2 * g.1 * y.1 * z.1) +
  p.b.B p.x * (r.2 * g.2 * f.1 * y.1 * z.1) +
  p.k * (f.2 * g.2 * r.1 * y.1 * z.1) +
  p.a.A p.x * (f.2 * y.2 * r.1 * g.1 * z.1) +
  p.b.A p.x * (g.2 * z.2 * r.1 * f.1 * y.1) +
  p.a.L p.x * (r.2 * y.2 * f.1 * g.1 * z.1) +
  p.b.L p.x * (r.2 * z.2 * f.1 * g.1 * y.1) +
  p.a.O p.k (p.b.B p.x) * (g.2 * y.2 * r.1 * f.1 * z.1) +
  p.b.O p.k (p.a.B p.x) * (f.2 * z.2 * r.1 * g.1 * y.1) +
  p.YY * (y.2 * z.2 * r.1 * f.1 * g.1) +
  p.a.C p.k (p.b.B p.x) * (r.2 * f.2 * g.2 * y.2 * z.1) +
  p.b.C p.k (p.a.B p.x) * (r.2 * f.2 * g.2 * z.2 * y.1) +
  p.RaYY * (r.2 * f.2 * y.2 * z.2 * g.1) +
  p.RbYY * (r.2 * g.2 * y.2 * z.2 * f.1) +
  p.abYY * (f.2 * g.2 * y.2 * z.2 * r.1)

namespace Walsh

def axis (s : ℝ) : Test := (1, s)

private lemma lift_signs (p : World) (r f g y z : ℝ) :
    poly p r f g y z = tensor p (axis r) (axis f) (axis g) (axis y) (axis z) := by
  unfold poly tensor axis
  dsimp
  ring

private lemma step_r (p : World) (r f g y z : Test) :
    weigh r (fun e ↦ tensor p (axis (sgn e)) f g y z) =
      2 * tensor p r f g y z := by
  simp only [weigh, weight, tensor, axis, sgn, Bool.false_eq_true, if_false, if_true]
  ring

private lemma step_f (p : World) (r f g y z : Test) :
    weigh f (fun e ↦ tensor p r (axis (sgn e)) g y z) =
      2 * tensor p r f g y z := by
  simp only [weigh, weight, tensor, axis, sgn, Bool.false_eq_true, if_false, if_true]
  ring

private lemma step_g (p : World) (r f g y z : Test) :
    weigh g (fun e ↦ tensor p r f (axis (sgn e)) y z) =
      2 * tensor p r f g y z := by
  simp only [weigh, weight, tensor, axis, sgn, Bool.false_eq_true, if_false, if_true]
  ring

private lemma step_y (p : World) (r f g y z : Test) :
    weigh y (fun e ↦ tensor p r f g (axis (sgn e)) z) =
      2 * tensor p r f g y z := by
  simp only [weigh, weight, tensor, axis, sgn, Bool.false_eq_true, if_false, if_true]
  ring

private lemma step_z (p : World) (r f g y z : Test) :
    weigh z (fun e ↦ tensor p r f g y (axis (sgn e))) =
      2 * tensor p r f g y z := by
  simp only [weigh, weight, tensor, axis, sgn, Bool.false_eq_true, if_false, if_true]
  ring

private lemma scale (r : Test) (g : Bool → ℝ) (t : ℝ) :
    weigh r (fun e ↦ t * g e) = t * weigh r g := by
  unfold weigh
  ring

theorem integrate (p : World) (r f g y z : Test) :
    measure (fun a b c d e ↦ poly p (sgn a) (sgn b) (sgn c) (sgn d) (sgn e) / 32)
      r f g y z = tensor p r f g y z := by
  unfold measure
  simp_rw [lift_signs, div_eq_inv_mul, scale, step_z, scale, step_y, scale, step_g, scale,
    step_f, scale, step_r]
  ring

end Walsh
end Three
