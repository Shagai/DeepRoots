import Three.Expand

/-!
# The five-sign probability polynomial

The two-source average defining the raw law is exactly the Walsh
polynomial divided by 32 on the five observed signs.
-/

noncomputable section
namespace Three

theorem Expansion.expanded_poly (p : World) (r : Bool) (f g y z : ℝ) :
    expanded p (sgn r) f g y z = poly p (sgn r) f g y z := by
  unfold expanded bilinear intercept slope poly Site.A Site.L Site.O Site.C
    World.YY World.RaYY World.RbYY World.abYY
  cases r <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] <;> ring

/-- The complete law in terms of its constant and fifteen even products. -/
theorem mass_poly {p : World} (hp : p.Valid) (r f g y z : Bool) :
    mass p r f g y z = poly p (sgn r) (sgn f) (sgn g) (sgn y) (sgn z) / 32 := by
  have hr : sgn r * sgn r = 1 := by cases r <;> simp [sgn]
  rw [mass, Expansion.raw_expanded hp hr, Expansion.expanded_poly]

end Three
