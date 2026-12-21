import Three.Identification

/-! Exact interface to the finite-sample calculation. The table is in
increasing binary order, F₁ in the lowest bit, Y₃ in the highest.
No Python, table parser or numerical library is trusted by this proof. -/

noncomputable section
namespace Three.Example
open Draw

def counts : Bool → Bool → Bool → Bool → Bool → ℕ × ℕ
  | false, false, false, false, false => (17884, 17896)
  | true, false, false, false, false => (5855, 5852)
  | false, true, false, false, false => (5073, 5064)
  | true, true, false, false, false => (2244, 2244)
  | false, false, true, false, false => (2244, 2244)
  | true, false, true, false, false => (7569, 7560)
  | false, true, true, false, false => (927, 924)
  | true, true, true, false, false => (3804, 3816)
  | false, false, false, true, false => (6948, 6936)
  | true, false, false, true, false => (2145, 2148)
  | false, true, false, true, false => (14447, 14456)
  | true, true, false, true, false => (5948, 5948)
  | false, false, true, true, false => (828, 828)
  | true, false, true, true, false => (2607, 2616)
  | false, true, true, true, false => (2337, 2340)
  | true, true, true, true, false => (9252, 9240)
  | false, false, false, false, true => (9252, 9240)
  | true, false, false, false, true => (2337, 2340)
  | false, true, false, false, true => (2607, 2616)
  | true, true, false, false, true => (828, 828)
  | false, false, true, false, true => (5948, 5948)
  | true, false, true, false, true => (14447, 14456)
  | false, true, true, false, true => (2145, 2148)
  | true, true, true, false, true => (6948, 6936)
  | false, false, false, true, true => (3804, 3816)
  | true, false, false, true, true => (927, 924)
  | false, true, false, true, true => (7569, 7560)
  | true, true, false, true, true => (2244, 2244)
  | false, false, true, true, true => (2244, 2244)
  | true, false, true, true, true => (5073, 5064)
  | false, true, true, true, true => (5855, 5852)
  | true, true, true, true, true => (17884, 17896)

theorem cell_counts (r f g y z : Bool) :
    experiment Left r f g y z = ((counts r f g y z).1 : ℝ) / 180224 ∧
    experiment Right r f g y z = ((counts r f g y z).2 : ℝ) / 180224 := by
  rw [experiment_eq left_valid, experiment_eq right_valid,
    mass_poly left_valid, mass_poly right_valid]
  norm_num [poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, Left, Right]
  cases r <;> cases f <;> cases g <;> cases y <;> cases z <;>
    norm_num [sgn, counts]

/-- The sign product tells the one-draw likelihood decision up to ties.
There can be ties of individual cells even with strictly positive masses. -/
theorem one_draw (r f g y z : Bool) :
    0 < experiment Left r f g y z ∧ 0 < experiment Right r f g y z ∧
    0 ≤ sgn r * sgn f * sgn y * sgn z *
      (experiment Right r f g y z - experiment Left r f g y z) := by
  rw [(cell_counts r f g y z).1, (cell_counts r f g y z).2]
  cases r <;> cases f <;> cases g <;> cases y <;> cases z <;>
    norm_num [sgn, counts]

end Three.Example
