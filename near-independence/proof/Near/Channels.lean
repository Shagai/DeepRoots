import Near.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical meaning of the channel coordinates

The validity conditions define a convenient subset of the paper's model.
Both gains are positive and the normalized error product is in (0,2].
-/

noncomputable section
namespace Near

theorem Site.timing {i : Site} (hi : i.Valid) : 0 < i.early ∧ i.early < 1 := by
  have hq : 0 < i.gain := by linarith [hi.gain0]
  exact ⟨div_pos hi.d0 hq, (div_lt_one hq).mpr (by unfold gain; linarith [hi.c0])⟩

/-- For sign errors the product of the means gives the moment at independence.
The determinant records independence without dividing by any cell. -/
theorem Model.det_zero {m : Model} (hm : m.Valid) :
    m.error 1 1 * m.error (-1) (-1) = m.error 1 (-1) * m.error (-1) 1 ↔
      m.lam = 1 := by
  have h : m.error 1 1 * m.error (-1) (-1) - m.error 1 (-1) * m.error (-1) 1 =
      (m.lam - 1) * m.a.gain * m.b.gain / 4 := by
    unfold error
    ring
  have ha : 0 < m.a.gain := by linarith [hm.left.gain0]
  have hb : 0 < m.b.gain := by linarith [hm.right.gain0]
  rw [← sub_eq_zero, h]
  simp [ha.ne', hb.ne', sub_eq_zero]

/-- All four joint error probabilities have a common positive margin. -/
theorem Model.error_floor {m : Model} (hm : m.Valid) {i j : ℝ}
    (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
    1/12 < m.error i j := by
  have ha : 0 < m.a.gain := by linarith [hm.left.gain0]
  have hb : 0 < m.b.gain := by linarith [hm.right.gain0]
  have hl := hm.lam0
  have h0 := mul_pos (mul_pos hl ha) hb
  have h1 := mul_le_mul
    (mul_le_mul hm.lam1 hm.left.gain1 ha.le (by norm_num))
    hm.right.gain1 hb.le (by norm_num)
  unfold error
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    linarith [hm.left.gain1, hm.right.gain1]

end Near
