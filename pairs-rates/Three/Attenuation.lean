import Three.Cells
import Three.Testing

/-!
# Two physically separated families whose observations approach each other

Keep the late weights fixed. Shrinking only the early contributions
by positive factors s and t keeps every point admissible and identifiable.
This supplementary family is separate from the numerical endpoint checks.
-/

noncomputable section
namespace Three.Weak
open Draw Testing
abbrev Cell := Bool × Bool × Bool × Bool × Bool

def P (s t : ℝ) : World :=
  ⟨1/3, ⟨3/11, 0, 1/4, 9/32*s, false, false⟩,
        ⟨1/3, 7/16, 1/4, 1/4*t, false, false⟩, true⟩
def Q (s t : ℝ) : World :=
  ⟨1/2, ⟨2/11, 0, 1/4, 1/4*s, false, false⟩,
        ⟨1/2, 1/3, 1/4, 9/32*t, false, false⟩, true⟩

structure Usable (s t : ℝ) : Prop where
  s0 : 0 < s
  s1 : s ≤ 1
  t0 : 0 < t
  t1 : t ≤ 1

def prob (p : World) (c : Cell) : ℝ :=
  experiment p c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2

variable {s t : ℝ}

theorem endpoints : P 1 1 = Example.Left ∧ Q 1 1 = Example.Right := by
  simp [P, Q, Example.Left, Example.Right]

theorem validP (h : Usable s t) : (P s t).Valid := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [P] <;> linarith [h.s0, h.s1, h.t0, h.t1]

theorem validQ (h : Usable s t) : (Q s t).Valid := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Q] <;> linarith [h.s0, h.s1, h.t0, h.t1]

theorem coincide (h : Usable s t) :
    Criterion (P s t) ∧ Criterion (Q s t) ∧ (P s t).x ≠ (Q s t).x ∧
      ThroughThree (experiment (P s t)) (experiment (Q s t)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, by norm_num [P, Q], ?_⟩
  rw [experiment_eq (validP h), experiment_eq (validQ h), triples_iff_pairs (validP h) (validQ h)]
  constructor <;>
    norm_num [World.YY, World.M, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, P, Q] <;> ring

theorem separation (h : Usable s t) :
    Example.target (experiment (Q s t)) - Example.target (experiment (P s t)) =
    3 / 2816 * s * t := by
  rw [experiment_eq (validP h), experiment_eq (validQ h)]
  unfold Example.target
  rw [fourth (validP h), fourth (validQ h)]
  norm_num [World.RaYY, World.M, Site.J, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, P, Q]
  ring

lemma probability {p : World} (hp : p.Valid) : Probability (prob p) := by
  obtain ⟨nn, tot⟩ := Three.probability hp
  refine ⟨fun _ ↦ nn _ _ _ _ _, ?_⟩
  simp only [prob, Cell, Fintype.sum_prod_type, Fintype.sum_bool]
  simpa [measure, weigh, weight, unitT] using tot

/-- The full difference polynomial contains three fourth-order contrasts. -/
theorem difference (h : Usable s t) (r f g y z : Bool) :
    prob (Q s t) (r, f, g, y, z) - prob (P s t) (r, f, g, y, z) =
      3 / (2816 * 32) * (s * t) *
      ((sgn r * sgn f + sgn r * sgn g / 4 + 3 * sgn f * sgn g / 4) * sgn y * sgn z) := by
  simp only [prob, experiment_eq (validP h), experiment_eq (validQ h),
    mass_poly (validP h), mass_poly (validQ h)]
  norm_num [poly, World.RaYY, World.RbYY, World.abYY, World.YY, World.Q, World.M, Site.C,
    Site.J, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, P, Q]
  ring

end Three.Weak
