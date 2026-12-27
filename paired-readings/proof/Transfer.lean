import Branches
import Extension

/-!
Full-panel extension. The input restriction involves only the physical
coordinates and equality of the eight final cells. The conclusion supplies
both pairs of actual timing and sign-error tables and equality on all three
marginals for either choice of the outsider partition.
-/
noncomputable section
namespace Paired.Panels
open Paired.Extension

def three (p : Last) : ℝ × ℝ × ℝ :=
  (sum3 fun r f g => p r f g * sign r * sign f,
   sum3 fun r f g => p r f g * sign r * sign g,
   sum3 fun r f g => p r f g * sign f * sign g)

theorem read_finals (m : Model) :
    three (finals m) = (m.a.B m.x, m.b.B m.x, m.a.B m.x * m.b.B m.x + m.C) := by
  have read_three (a b c : ℝ) : three (even3 a b c) = (a,b,c) := by
    simp only [three, Prod.mk.injEq, sum3, even3, sign, Bool.false_eq_true, if_false, if_true]
    exact ⟨by ring, by ring, by ring⟩
  rw [expand_final, read_three]

theorem time_install (a : Report) (i : Site) (e f : Bool) :
    time (a.install i) e f = a.times.cell e f := by
  cases e <;> cases f
  · exact a.time_cells.2.2.2.symm
  · exact a.time_cells.2.2.1.symm
  · exact a.time_cells.2.1.symm
  · exact a.time_cells.1.symm

theorem err_install (a : Report) (i : Site) (e f : Bool) :
    err (a.install i) (sign e) (sign f) = a.errors.cell e f := by
  cases e <;> cases f
  · rw [a.error_cells.2.2.2]; simp [sign, err, Report.install]; ring
  · rw [a.error_cells.2.2.1]; simp [sign, err, Report.install]; ring
  · rw [a.error_cells.2.1]; simp [sign, err, Report.install]; ring
  · rw [a.error_cells.1]; simp [sign, err, Report.install]

lemma channel_installed {a : Report} {ε : ℝ} (i : Site) (ha : a.Admissible ε) :
    Channel (a.install i) := by
  constructor
  · intro e f
    rw [time_install]
    exact (ha.timeNear e f).2.1.le
  · intro e f
    rw [err_install]
    exact (ha.errorNear e f).2.1

def IsLaw (p : Law) : Prop :=
  Positive p ∧ sum3 p.1 = 1 ∧ sum4 p.2.1 = 1 ∧ sum4 p.2.2 = 1

theorem installed_pmf {m : Model} {a b : Report} {ε : ℝ}
    (hm : (install_pair m a b).Bounds) (ha : a.Admissible ε) (hb : b.Admissible ε)
    (s : Bool) : IsLaw (sample (install_pair m a b) s) := by
  rw [sample_eq]
  exact ⟨positive hm (channel_installed m.a ha) (channel_installed m.b hb), normalized _⟩

theorem fixed_finals (m : Model) (a b : Report) (s : Bool) :
    (sample (install_pair m a b) s).1 = finals m := by
  rw [sample_eq]
  rfl

theorem universal {m n : Model} {ε : ℝ}
    (hm : StrictModel m) (hn : StrictModel n) (same : finals m = finals n) (hε : 0 < ε) :
    ∃ a b c d : Report, Match a c m.a.s n.a.s ε ∧ Match b d m.b.s n.b.s ε ∧
      ∀ s t : Bool, IsLaw (sample (install_pair m a b) s) ∧
        IsLaw (sample (install_pair n c d) t) ∧
        sample (install_pair m a b) s = sample (install_pair n c d) t := by
  have A := congrArg three same
  rw [read_finals, read_finals, Prod.mk.injEq, Prod.mk.injEq] at A
  obtain ⟨a, b, c, d, h, k, hl, hr, eq⟩ :=
    two_site_extension hm hn A.1 A.2.1 A.2.2 hε
  exact ⟨a,b,c,d,h,k, fun s t =>
    ⟨installed_pmf hl h.left k.left s, installed_pmf hr h.right k.right t,
      (all_cells _ _ s t).mpr eq⟩⟩

end Paired.Panels
