import Near.Model
import Near.Construction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pair with fixed switches

The free weights `a` and `b` set the two gains in the first model.
The rate match is algebraic and does not depend on this final scaling.
-/

noncomputable section
namespace Near.Construction

def w (h s k : ℝ) : ℝ := h * s * k

def rho (p w : ℝ) : ℝ := (w + 14*p) / (w + 3500/243*p)

/-- Independent errors. The site fields give the switch, the no-copy
probability, then the late and early weights. -/
def first (p g h s a b : ℝ) : Model :=
  ⟨1/7, ⟨6/7, g, a, 7*p*a⟩, ⟨7/10, h, 3/10*h*s*b, b⟩, 1⟩

/-- A different physical design with the same late weights. -/
def second (p g h s a b l : ℝ) : Model :=
  ⟨1/3, ⟨20/21, 9/7*g, a, 49/3*p*a⟩, ⟨1/2, 27/25*h, 3/10*h*s*b, 5/9*b⟩, l⟩

def a (p : ℝ) : ℝ := (3/10)/(1+7*p)
def b (h s : ℝ) : ℝ := (3/10)/(1+3/10*h*s)

def left (p B : ℝ) : Model :=
  first p (g B) (h p B) (s p B) (a p) (b (h p B) (s p B))

def right (p B : ℝ) : Model :=
  second p (g B) (h p B) (s p B) (a p) (b (h p B) (s p B))
    (rho p (w (h p B) (s p B) (k p B)))

variable {p B : ℝ}

/-- The identity fixing the shared second moment. -/
theorem k_eq (e : Root p B) :
    k p B = B * (1 - 9/10 * h p B) + 144/245 * g B * h p B := by
  have hn := e.npos.ne'
  unfold k h
  field_simp
  unfold N T J g
  ring

theorem kJ_eq (e : Root p B) :
    k p B * J B = (1 + g B * p) * (1 - 9/10 * h p B) := by
  have hn := e.npos.ne'
  unfold k h
  field_simp
  unfold N
  ring

theorem s_eq (e : Root p B) :
    B * (1+s p B) - s p B * k p B * X p B = 480/7*p := by
  have hd := e.denom.ne'
  unfold s
  field_simp
  ring

theorem balance (e : Root p B) :
    (p + 43/49 - B) * (1 + s p B) = s p B * k p B * Z p B := by
  have hs : 0 < 1 + s p B := by linarith [e.s0]
  have eq := e.zero
  unfold F at eq
  field_simp at eq
  linarith

end Near.Construction
