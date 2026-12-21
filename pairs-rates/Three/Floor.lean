import Three.Attenuation

/-! The scaled cell probabilities are bilinear in the two factors.
Interpolation of all four corners supplies a uniform positive floor. -/

noncomputable section
namespace Three.Weak
open Draw
variable {s t : ℝ}

private def bit (d : Bool) : ℝ := if d then 1 else 0

private def kernel (model : ℝ → ℝ → World) (a b : ℝ) (r f g y z : Bool) : ℝ :=
  poly (model a b) (sgn r) (sgn f) (sgn g) (sgn y) (sgn z) / 32

private lemma above_floor (h : Usable s t) (v : ℝ → ℝ → ℝ)
    (lo : ∀ a b : Bool, 1 / 512 ≤ v (bit a) (bit b))
    (e : v s t = (1-s)*(1-t)*v 0 0 + s*(1-t)*v 1 0 +
      (1-s)*t*v 0 1 + s*t*v 1 1) : 1 / 512 ≤ v s t := by
  have a := mul_nonneg (sub_nonneg.mpr h.s1) (sub_nonneg.mpr h.t1)
  have b := mul_nonneg h.s0.le (sub_nonneg.mpr h.t1)
  have c := mul_nonneg (sub_nonneg.mpr h.s1) h.t0.le
  have d := mul_nonneg h.s0.le h.t0.le
  have l := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (lo false false) a) (mul_le_mul_of_nonneg_left (lo true false) b))
    (mul_le_mul_of_nonneg_left (lo false true) c)) (mul_le_mul_of_nonneg_left (lo true true) d)
  simp only [bit, Bool.false_eq_true, if_true, if_false] at l
  rw [e]
  linarith

-- Each finite check covers the 32 outcomes at all four corners.
set_option maxHeartbeats 1300000 in
private lemma cornersP (r f g y z : Bool) :
    ∀ a b : Bool, 1 / 512 ≤ kernel P (bit a) (bit b) r f g y z := by
  intro a b
  unfold kernel
  norm_num [poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, P]
  ring_nf
  cases r <;> cases f <;> cases g <;> cases y <;> cases z <;> cases a <;> cases b <;>
    norm_num [bit, sgn]

lemma floorP (h : Usable s t) (w : Cell) : 1 / 512 ≤ prob (P s t) w := by
  obtain ⟨r, f, g, y, z⟩ := w
  simp only [prob, experiment_eq (validP h), mass_poly (validP h)]
  apply above_floor h (fun u v ↦ kernel P u v r f g y z) (cornersP r f g y z)
  norm_num [kernel, bit, poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, P]
  ring

-- Each finite check covers the 32 outcomes at all four corners.
set_option maxHeartbeats 1300000 in
private lemma cornersQ (r f g y z : Bool) :
    ∀ a b : Bool, 1 / 512 ≤ kernel Q (bit a) (bit b) r f g y z := by
  intro a b
  unfold kernel
  norm_num [poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, Q]
  ring_nf
  cases r <;> cases f <;> cases g <;> cases y <;> cases z <;> cases a <;> cases b <;>
    norm_num [bit, sgn]

lemma floorQ (h : Usable s t) (w : Cell) : 1 / 512 ≤ prob (Q s t) w := by
  obtain ⟨r, f, g, y, z⟩ := w
  simp only [prob, experiment_eq (validQ h), mass_poly (validQ h)]
  apply above_floor h (fun u v ↦ kernel Q u v r f g y z) (cornersQ r f g y z)
  norm_num [kernel, bit, poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, Q]
  ring

end Three.Weak
