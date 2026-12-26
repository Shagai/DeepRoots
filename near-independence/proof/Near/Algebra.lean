import Near.Pair
import Mathlib.Tactic.LinearCombination

/-!
# Matching the four moments with two readings

Each coordinate reduces to one scalar identity. The coefficient 7/250
is the change in the active moment per unit of residual slope.
-/

noncomputable section
namespace Near.Construction

private theorem coordinate {p w y v v' d : ℝ} (hp : 0 < p) (hw : 0 < w)
    (hy : y - w * v = d * (w + 14*p)) (hv : v' - v = 7/250 * d) :
    y + 14*p*v = rho p w * (y + 3500/243*p*v') := by
  rw [show y = d * (w + 14*p) + w*v by linarith,
      show v' = 7/250*d + v by linarith]
  have hn : 0 < w + 3500/243*p := by positivity
  unfold rho
  field_simp
  ring

/-- The active final-to-final moment at a given reference switch. -/
def Q (x g h : ℝ) : ℝ := 1 - (1-x) * (g+h-2*g*h)

private theorem match_coordinates {p B g h s k : ℝ}
    (hp : 0 < p) (hw : 0 < w h s k)
    (hb : B = 1 - 43/49*g)
    (eq2 : k * (1-6/7*g) = (1+g*p)*(1-9/10*h))
    (eq3 : B*(1+s) - s*k*(1+198/49*h) = 480/7*p)
    (eq4 : (p+43/49-B)*(1+s) = s*k*((18*h-13)/7)) :
    let l := rho p (w h s k)
    w h s k + 14*p*1 = l * (w h s k + 3500/243*p*1) ∧
    (1+g*p)*h*s*(1-9/10*h) + 14*p*(1-6/7*g) =
      l * ((1+g*p)*h*s*(1-9/10*h) + 3500/243*p*(1-6/7*g)) ∧
    (1+s)*B*h + 14*p*(1-6/7*h) =
      l * ((1+s)*B*h + 3500/243*p*(1-2/3*(27/25*h))) ∧
    (1+g*p)*(1+s)*h + 14*p*Q (1/7) g h =
      l * ((1+g*p)*(1+s)*h + 3500/243*p*Q (1/3) (9/7*g) (27/25*h)) := by
  have e3 : (1+s)*B*h - w h s k*(1-6/7*h) = 240/49*h*(w h s k+14*p) := by
    unfold w
    linear_combination h * eq3
  refine ⟨coordinate (d := 0) hp hw (by ring) (by ring),
    coordinate (d := 0) hp hw ?_ (by ring),
    coordinate (d := 240/49*h) hp hw e3 (by ring),
    coordinate (d := (1+g)*(240/49*h)) hp hw ?_ ?_⟩
  · unfold w
    linear_combination -h*s * eq2
  · unfold Q w
    unfold w at e3
    linear_combination (1+g)*e3 + g*h*eq4 - h*(1+s)*hb
  · unfold Q
    ring


private theorem algebra {p B g h s k : ℝ} (a b : ℝ)
    (hp : 0 < p) (hw : 0 < w h s k)
    (hb : B = 1 - 43/49*g)
    (hk : k = B*(1-9/10*h) + 144/245*g*h)
    (eq2 : k * (1-6/7*g) = (1+g*p)*(1-9/10*h))
    (eq3 : B*(1+s) - s*k*(1+198/49*h) = 480/7*p)
    (eq4 : (p+43/49-B)*(1+s) = s*k*((18*h-13)/7)) :
    Match (first p g h s a b) (second p g h s a b (rho p (w h s k))) := by
  obtain ⟨d0, d2, d3, d23⟩ := match_coordinates hp hw hb eq2 eq3 eq4
  generalize rho p (w h s k) = l at *
  have k₁ : (first p g h s a b).k = k := by
    rw [hk, hb]
    simp only [Model.k, Model.C, Site.B, Site.copy, first]
    ring
  have k₂ : (second p g h s a b l).k = k := by
    rw [hk, hb]
    simp only [Model.k, Model.C, Site.B, Site.copy, second]
    ring
  refine ⟨?_, ?_, k₁.trans k₂.symm, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Site.B, Site.copy, first, second]
    ring
  · simp only [Site.B, Site.copy, first, second]
    ring
  · simp only [Site.A, first, second]
    ring
  · simp only [Site.A, first, second]
    ring
  · unfold Model.D0
    rw [k₁, k₂]
    simp only [Model.M, first, second]
    unfold w at d0
    linear_combination 3/10*a*b*d0
  · simp only [Model.D2, Model.M, Site.B, Site.J, Site.A, Site.copy, first, second]
    linear_combination 3/10*a*b*d2
  · simp only [Model.D3, Model.M, Site.B, Site.J, Site.A, Site.copy, first, second]
    rw [hb] at d3
    linear_combination 3/10*a*b*d3
  · simp only [Model.D23, Model.Q, Model.M, Site.A, first, second]
    unfold Q at d23
    linear_combination 3/10*a*b*d23

variable {p B : ℝ}

theorem w_pos (e : Root p B) : 0 < w (h p B) (s p B) (k p B) :=
  mul_pos (mul_pos (by linarith [e.h0]) (by linarith [e.s0])) (by linarith [e.k0])

/-- Any certified zero gives equality of the eleven observable summaries. -/
theorem same (e : Root p B) : Match (left p B) (right p B) :=
  algebra _ _ e.p0 (w_pos e) (by unfold g; ring) (k_eq e) (kJ_eq e) (s_eq e) (balance e)

end Near.Construction
