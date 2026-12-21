import Three.Raw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conditional kernels for the five-sign law

Condition on the reference source D and realized reference sign R. Each
site kernel is affine in its final mean, plus a term linear in the shared
outsider source H. Averaging H cancels both linear terms but preserves
their product. Signs of reading gains are retained throughout.
-/

noncomputable section
namespace Three.Expansion

/-- Mean final at an active site. -/
def active (i : Site) (D R : ℝ) : ℝ := (1 - i.t) * D + i.t * R

/-- Coefficient of H in the conditional oriented reading mean. -/
def loading (i : Site) (shared : Bool) : ℝ := if shared then i.d * i.r else 0

/-- Moving the post-copy contribution into the final mean leaves a term in H
only for shared outsiders. For a member the denominator is positive by t < 1. -/
theorem site_means {i : Site} (hi : i.Valid) {shared : Bool}
    (hshared : shared = true → i.mem = false)
    {D R : ℝ} (hD : D * D = 1) (hR : R * R = 1) (H : ℝ) :
    i.v shared D H R = i.U * i.m D R - i.lam * R + loading i shared * H ∧
    i.w shared D H R = i.V + i.lam * R * i.m D R +
      loading i shared * H * active i D R := by
  cases hm : i.mem with
  | false =>
    cases shared <;>
      simp only [Site.v, Site.w, Site.source, Site.U, Site.V, Site.lam, Site.alpha,
        Site.rho, Site.ret, active, loading, hm, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> ring
  | true =>
    have hs : shared = false := by
      cases h : shared with
      | false => rfl
      | true => exact absurd ((hshared h).symm.trans hm) Bool.false_ne_true
    have hlam : i.lam * (1 - i.t) = i.d * i.t := by
      simp only [Site.lam, Site.rho, hm, if_true]
      exact div_mul_cancel₀ _ (sub_pos.mpr hi.t1).ne'
    have hV : i.V = i.c + i.d - i.lam := by
      simp only [Site.V, Site.alpha, Site.lam, hm, if_true]
    simp only [Site.v, Site.w, Site.source, Site.U, Site.alpha, hV, hm, if_true,
      loading, hs, Bool.false_eq_true, if_false, Site.m]
    constructor
    · linear_combination (R - i.r * D) * hlam
    · linear_combination i.d * (1 - i.t) * i.r * hD - i.lam * i.t * hR +
        (1 - R * i.r * D) * hlam

def intercept (i : Site) (R f y : ℝ) : ℝ :=
  1 - y * i.S * i.lam * R + f * y * i.S * i.V

def slope (i : Site) (R f y : ℝ) : ℝ :=
  f + y * i.S * i.U + f * y * i.S * i.lam * R

def base (i : Site) (D R f y : ℝ) : ℝ :=
  intercept i R f y + slope i R f y * i.m D R

def correction (i : Site) (D R f y : ℝ) : ℝ :=
  y * i.S * (1 + f * active i D R)

theorem kernel_eq {i : Site} (hi : i.Valid) {shared : Bool}
    (hshared : shared = true → i.mem = false)
    {D R : ℝ} (hD : D * D = 1) (hR : R * R = 1) (H f y : ℝ) :
    i.kernel shared D H R f y =
      (base i D R f y + H * loading i shared * correction i D R f y) / 4 := by
  obtain ⟨hv, hw⟩ := site_means hi hshared hD hR H
  rw [Site.kernel, hv, hw, base, intercept, slope, correction]
  ring

/-- Unscaled product after averaging the two values of H. -/
def product (p : World) (D R f g y z : ℝ) : ℝ :=
  base p.a D R f y * base p.b D R g z +
  p.M * (correction p.a D R f y * correction p.b D R g z)

theorem given_sum {p : World} (hp : p.Valid) {D R : ℝ}
    (hD : D * D = 1) (hR : R * R = 1) (f g y z : ℝ) :
    given p D 1 R f g y z + given p D (-1) R f g y z =
      (1 + p.x * R * D) * product p D R f g y z / 16 := by
  have ha := kernel_eq hp.va (fun h => (hp.outside h).1) hD hR
  have hb := kernel_eq hp.vb (fun h => (hp.outside h).2) hD hR
  have hM : p.M = loading p.a p.shared * loading p.b p.shared := by
    cases hs : p.shared <;> simp only [World.M, loading, hs, Bool.false_eq_true,
      if_false, if_true] <;> ring
  simp only [given, ha, hb, product, hM]
  ring

end Three.Expansion
