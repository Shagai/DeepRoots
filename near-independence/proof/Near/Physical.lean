import Near.Validity

/-!
# Feasibility of the fixed-switch construction

The first gain at each site is 3/10.  Both gains of the second model
are bounded in [1/6, 1/3]. The early probabilities at site 2 go to zero
at the same order as the dependence gap. Those at site 3 stay interior.
-/

noncomputable section
namespace Near.Construction

variable {p B : ℝ}

private theorem gains {p h s : ℝ} (hp : 0 < p) (hp' : p ≤ 1/100)
    (hh : 0 < h) (hs : 0 < s) :
    let a₀ := a p
    let b₀ := b h s
    a₀ + 7*p*a₀ = 3/10 ∧ 3/10*h*s*b₀ + b₀ = 3/10 ∧
    (1/6 ≤ a₀ + 49/3*p*a₀ ∧ a₀ + 49/3*p*a₀ ≤ 1/3) ∧
    (1/6 ≤ 3/10*h*s*b₀ + 5/9*b₀ ∧ 3/10*h*s*b₀ + 5/9*b₀ ≤ 1/3) := by
  have ha : 0 < a p := by unfold a; positivity
  have hb : 0 < b h s := by unfold b; positivity
  have hpa := mul_pos hp ha
  have hsb := mul_pos (mul_pos hh hs) hb
  have ea : a p + 7*p*a p = 3/10 := by unfold a; field_simp
  have eb : 3/10*h*s*b h s + b h s = 3/10 := by unfold b; field_simp; ring
  dsimp only
  exact ⟨ea, eb, ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hp' ha.le]⟩,
    ⟨by linarith, by linarith⟩⟩

theorem valid (e : Root p B) : (left p B).Valid ∧ (right p B).Valid := by
  have hp := e.p0
  have hg : 0 < g B := by linarith [e.g0]
  have hh : 0 < h p B := by linarith [e.h0]
  have hs : 0 < s p B := by linarith [e.s0]
  have ha : 0 < a p := by unfold a; positivity
  have hb : 0 < b (h p B) (s p B) := by unfold b; positivity
  obtain ⟨ea, eb, ⟨a0, a1⟩, b0, b1⟩ := gains hp e.p1 hh hs
  obtain ⟨lo, hi⟩ := gap e
  constructor
  · refine ⟨by norm_num [left, first], by norm_num [left, first], ?_, ?_,
      by norm_num [left, first], by norm_num [left, first]⟩
    · constructor <;> simp only [left, first, Site.gain] <;>
        first | assumption | positivity | linarith [e.g1]
    · constructor <;> simp only [left, first, Site.gain] <;>
        first | assumption | positivity | linarith [e.h1]
  · refine ⟨by norm_num [right, second], by norm_num [right, second], ?_, ?_,
      by linarith [e.p1], by linarith⟩
    · constructor <;> simp only [right, second, Site.gain] <;>
        first | assumption | positivity | linarith [e.g1]
    · constructor <;> simp only [right, second, Site.gain] <;>
        first | assumption | positivity | linarith [e.h1]


theorem excess (e : Root p B) : 1/20 < (left p B).C := by
  have lo := mul_lt_mul_of_pos e.g0 e.h0 (by norm_num) (by linarith [e.h0])
  simp only [left, first, Model.C]
  linarith only [lo]

theorem different (e : Root p B) :
    let m := left p B
    let n := right p B
    m.x ≠ n.x ∧ m.a.r ≠ n.a.r ∧ m.b.r ≠ n.b.r ∧
    m.a.copy ≠ n.a.copy ∧ m.b.copy ≠ n.b.copy := by
  simp only [left, first, right, second, Site.copy]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · linarith [e.g0]
  · linarith [e.h0]

private theorem timing_two {p a : ℝ} (hp : 0 < p) (hp' : p ≤ 1/100) (ha : 0 < a) :
    6*p < 7*p*a / (a + 7*p*a) ∧ 7*p*a / (a + 7*p*a) < 7*p ∧
    14*p < 49/3*p*a / (a + 49/3*p*a) ∧ 49/3*p*a / (a + 49/3*p*a) < 17*p := by
  have u := mul_pos hp ha
  have v := mul_pos hp u
  have t := mul_le_mul_of_nonneg_right hp' u.le
  have l : 0 < a + 7*p*a := by positivity
  have r : 0 < a + 49/3*p*a := by positivity
  exact ⟨(lt_div_iff₀ l).mpr (by linarith), (div_lt_iff₀ l).mpr (by linarith),
    (lt_div_iff₀ r).mpr (by linarith), (div_lt_iff₀ r).mpr (by linarith)⟩

theorem early_two (e : Root p B) :
    6*p < (left p B).a.early ∧ (left p B).a.early < 7*p ∧
    14*p < (right p B).a.early ∧ (right p B).a.early < 17*p := by
  have hp := e.p0
  exact timing_two (a := a p) hp e.p1 (by unfold a; positivity)

private theorem timing_three {h s b : ℝ} (hb : 0 < b)
    (lo : 4/5*(1/7) < h*s) (hi : h*s < 17/20*5) :
    3/10 < b / (3/10*h*s*b + b) ∧ b / (3/10*h*s*b + b) < 97/100 ∧
    3/10 < 5/9*b / (3/10*h*s*b + 5/9*b) ∧ 5/9*b / (3/10*h*s*b + 5/9*b) < 97/100 := by
  have u := mul_lt_mul_of_pos_right lo hb
  have v := mul_lt_mul_of_pos_right hi hb
  have l : 0 < 3/10*h*s*b + b := by linarith
  have r : 0 < 3/10*h*s*b + 5/9*b := by linarith
  exact ⟨(lt_div_iff₀ l).mpr (by linarith), (div_lt_iff₀ l).mpr (by linarith),
    (lt_div_iff₀ r).mpr (by linarith), (div_lt_iff₀ r).mpr (by linarith)⟩

theorem early_three (e : Root p B) :
    3/10 < (left p B).b.early ∧ (left p B).b.early < 97/100 ∧
    3/10 < (right p B).b.early ∧ (right p B).b.early < 97/100 := by
  have hh : 0 < h p B := by linarith [e.h0]
  have hs : 0 < s p B := by linarith [e.s0]
  exact timing_three (b := b (h p B) (s p B)) (by unfold b; positivity)
    (mul_lt_mul_of_pos e.h0 e.s0 (by norm_num) hs)
    (mul_lt_mul_of_pos e.h1 e.s1 hh (by norm_num))

end Near.Construction
