import Near.Channels
import Near.Sampling

/-!
# Identification at a fixed error multiplier

In the shared-source class `Model.Valid`, the labelled law determines every
model coordinate once the normalized mean product of the error signs is fixed.
The proof uses the sixteen cells with positive reference sign. It first
recovers the eleven quantities of `Match`, then removes the ordinary terms
from the four moments involving both readings. The resulting conditional
moments determine both no-copy probabilities and the reference switch.
-/

noncomputable section

namespace Near
open Sampling

variable {m n : Model}

/-- A constant, two first-order terms and an interaction on two signs. -/
private def quad (a b c d : ℝ) (s t : Bool) : ℝ :=
  a + sgn s * b + sgn t * c + sgn s * sgn t * d

private lemma recover_quad {a b c d A B C D : ℝ}
    (e : ∀ s t, quad a b c d s t = quad A B C D s t) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  have pp := e true true
  have pn := e true false
  have np := e false true
  have nn := e false false
  simp only [quad, show sgn true = 1 from rfl, show sgn false = -1 from rfl] at pp pn np nn
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (pp + pn + np + nn) / 4
  · linear_combination (pp + pn - np - nn) / 4
  · linear_combination (pp - pn + np - nn) / 4
  · linear_combination (pp - pn - np + nn) / 4

/-- With the reference fixed at +1, each coefficient in the reading signs
is itself a four-term expansion in the final signs. -/
private lemma slice (m : Model) (f g y z : Bool) :
    expanded m (sgn true) (sgn f) (sgn g) (sgn y) (sgn z) =
      quad (quad 1 (m.a.B m.x) (m.b.B m.x) m.k f g)
        (quad (m.a.c * m.a.B m.x) m.a.A (m.a.c * m.k) (m.a.A * m.b.B m.x) f g)
        (quad (m.b.c * m.b.B m.x) (m.b.c * m.k) m.b.A (m.b.A * m.a.B m.x) f g)
        (quad m.D0 m.D2 m.D3 m.D23 f g) y z := by
  simp only [expanded, quad, show sgn true = 1 from rfl]
  ring

private lemma b_pos {i : Site} (hi : i.Valid) (hx : 0 < m.x) : 0 < i.B m.x :=
  add_pos (sub_pos.mpr hi.g1) (mul_pos (mul_pos hx hi.g0) hi.r0)

/-- Converse of `experiment_eq`. All eleven quantities used in the cell
expansion are determined by the labelled probabilities. -/
theorem match_of_experiment_eq (hm : m.Valid) (hn : n.Valid)
    (same : ∀ r f g y z, experiment m r f g y z = experiment n r f g y z) :
    Match m n := by
  have cells := same true
  simp only [experiment_expanded hm, experiment_expanded hn, slice,
    div_left_inj' (by norm_num : (32 : ℝ) ≠ 0)] at cells
  have coeff (f g : Bool) := recover_quad (cells f g)
  obtain ⟨_, b2, b3, k⟩ := recover_quad (fun f g => (coeff f g).1)
  obtain ⟨l2, a2, _, _⟩ := recover_quad (fun f g => (coeff f g).2.1)
  obtain ⟨l3, _, a3, _⟩ := recover_quad (fun f g => (coeff f g).2.2.1)
  obtain ⟨d0, d2, d3, d23⟩ := recover_quad (fun f g => (coeff f g).2.2.2)
  rw [← b2] at l2
  rw [← b3] at l3
  exact ⟨b2, b3, k, mul_right_cancel₀ (b_pos hm.left hm.x0).ne' l2,
    mul_right_cancel₀ (b_pos hm.right hm.x0).ne' l3, a2, a3, d0, d2, d3, d23⟩

/-- The residual in the reading pair moment `D0` gives the common signal strength.
Divide the other three residuals by that strictly positive strength. -/
private lemma conditional_moments (hm : m.Valid) (hl : m.lam = n.lam) (e : Match m n) :
    m.a.J m.x = n.a.J n.x ∧ m.b.J m.x = n.b.J n.x ∧ m.Q = n.Q := by
  have hM : m.M = n.M := by
    have h := e.d0
    simp only [Model.D0, ← hl, ← e.c2, ← e.c3, ← e.k] at h
    exact add_left_cancel (mul_left_cancel₀ hm.lam0.ne' h)
  have pos : 0 < m.M :=
    mul_pos (mul_pos (mul_pos hm.left.d0 hm.right.d0) hm.left.r0) hm.right.r0
  have cancel {u a b : ℝ} (h : m.lam * (u + m.M * a) = m.lam * (u + m.M * b)) : a = b :=
    mul_left_cancel₀ pos.ne' (add_left_cancel (mul_left_cancel₀ hm.lam0.ne' h))
  have h2 := e.d2
  have h3 := e.d3
  have h23 := e.d23
  simp only [Model.D2, Model.D3, Model.D23, ← hl, ← hM, ← e.a2, ← e.a3, ← e.b2, ← e.b3,
    ← e.c2, ← e.c3] at h2 h3 h23
  exact ⟨cancel h2, cancel h3, cancel h23⟩

/-- When both outsider switches are active, four times the probability
of two disagreements factors in two ways. Each exposes one no-copy probability. -/
private lemma disagreements (m : Model) :
    2 * (1 - m.b.J m.x) * m.a.g = 1 - m.a.J m.x - m.b.J m.x + m.Q ∧
    2 * (1 - m.a.J m.x) * m.b.g = 1 - m.a.J m.x - m.b.J m.x + m.Q := by
  unfold Site.J Site.copy Model.Q
  constructor <;> ring

private lemma disagreement_pos {i : Site} (hi : i.Valid) (hx : m.x < 1) :
    0 < 2 * (1 - i.J m.x) := by
  have h : 1 - i.J m.x = (1 - m.x) * i.g := by
    unfold Site.J Site.copy
    ring
  rw [h]
  exact mul_pos (by norm_num) (mul_pos (sub_pos.mpr hx) hi.g0)

/-- The reference switch and no-copy probability turn `B` into an equation
for the site switch. Its solution makes the early weight recoverable from `A`. -/
private lemma recover_site {i j : Site} {x y : ℝ} (hi : i.Valid) (hx : 0 < x)
    (hxy : x = y) (hg : i.g = j.g) (hb : i.B x = j.B y)
    (hc : i.c = j.c) (ha : i.A = j.A) : i = j := by
  simp only [Site.B, Site.copy, ← hxy, ← hg] at hb
  have hr : i.r = j.r := mul_left_cancel₀ (mul_pos hx hi.g0).ne' (add_left_cancel hb)
  simp only [Site.A, ← hc, ← hg, ← hr] at ha
  have hd : i.d = j.d := mul_right_cancel₀ hi.g0.ne'
    (mul_right_cancel₀ (sub_pos.mpr hi.r1).ne' (add_left_cancel ha))
  cases i
  cases j
  rw [Site.mk.injEq]
  exact ⟨hr, hg, hc, hd⟩

/-- A fixed normalized mean product of the errors suffices to identify
the entire valid shared-source model from exact labelled probabilities. -/
theorem calibrated (hm : m.Valid) (hn : n.Valid) (hl : m.lam = n.lam)
    (same : ∀ r f g y z, experiment m r f g y z = experiment n r f g y z) : m = n := by
  have e := match_of_experiment_eq hm hn same
  obtain ⟨ja, jb, q⟩ := conditional_moments hm hl e
  obtain ⟨a, b⟩ := disagreements m
  obtain ⟨a', b'⟩ := disagreements n
  rw [← ja, ← jb, ← q] at a' b'
  have ga : m.a.g = n.a.g :=
    mul_left_cancel₀ (disagreement_pos hm.right hm.x1).ne' (a.trans a'.symm)
  have gb : m.b.g = n.b.g :=
    mul_left_cancel₀ (disagreement_pos hm.left hm.x1).ne' (b.trans b'.symm)
  simp only [Site.J, Site.copy, ← ga] at ja
  have x : m.x = n.x := mul_right_cancel₀ hm.left.g0.ne' (add_left_cancel ja)
  have left := recover_site hm.left hm.x0 x ga e.b2 e.c2 e.a2
  have right := recover_site hm.right hm.x0 x gb e.b3 e.c3 e.a3
  cases m
  cases n
  rw [Model.mk.injEq]
  exact ⟨x, left, right, hl⟩

/-- Independence of both competing error tables fixes the multiplier at one.
The equalities are the zero-determinant tests for binary tables. -/
theorem calibrated_independent (hm : m.Valid) (hn : n.Valid)
    (em : m.error 1 1 * m.error (-1) (-1) = m.error 1 (-1) * m.error (-1) 1)
    (en : n.error 1 1 * n.error (-1) (-1) = n.error 1 (-1) * n.error (-1) 1)
    (same : ∀ r f g y z, experiment m r f g y z = experiment n r f g y z) : m = n :=
  calibrated hm hn (((Model.det_zero hm).mp em).trans ((Model.det_zero hn).mp en).symm) same

end Near
