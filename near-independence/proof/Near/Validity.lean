import Near.Algebra
import Near.Channels

/-!
# Uniform margins and the size of the perturbation

The free scale p can approach zero with both triples of switches fixed.
The constraints below apply at every zero certified on the rectangle.
-/

noncomputable section
namespace Near.Construction

variable {p B : ℝ}

theorem gap (e : Root p B) :
    let l := (right p B).lam
    p/4 < 1 - l ∧ 1 - l < 13*p := by
  have hp := e.p0
  have h₁ := e.h0
  have h₂ := e.h1
  have s₁ := e.s0
  have s₂ := e.s1
  have k₁ := e.k0
  have k₂ := e.k1
  have hp' := e.p1
  have lo := mul_lt_mul_of_pos
    (mul_lt_mul_of_pos h₁ s₁ (by norm_num) (by linarith)) k₁
    (by norm_num) (by linarith)
  have hi := mul_lt_mul_of_pos
    (mul_lt_mul_of_pos h₂ s₂ (by linarith) (by norm_num)) k₂
    (by linarith [mul_pos (show 0 < h p B by linarith) (show 0 < s p B by linarith)])
    (by norm_num)
  let z := w (h p B) (s p B) (k p B)
  have hlow : 98/13 < 3500*p + 243*z := by unfold z w; linarith
  have hhigh : 3500*p + 243*z < 392 := by unfold z w; linarith
  have hpz : 0 < 3500*p + 243*z := by linarith
  have eq : 1 - (right p B).lam = 98*p/(3500*p+243*z) := by
    change 1 - rho p z = _
    have hz : 0 < z + 3500/243*p := by linarith
    unfold rho
    rw [← div_self hz.ne', ← sub_div, div_eq_div_iff hz.ne' hpz.ne']
    ring
  dsimp only
  rw [eq]
  exact ⟨(lt_div_iff₀ hpz).2 (by linarith [mul_lt_mul_of_pos_left hhigh hp]),
    (div_lt_iff₀ hpz).2 (by linarith [mul_lt_mul_of_pos_left hlow hp])⟩

end Near.Construction
