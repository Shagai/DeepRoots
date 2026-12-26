import Mathlib.Data.Real.Basic

/-!
# Fixed switches and a single continuous equation

`p` controls the early probability at site 2.  `B` will be the observed
reference agreement moment there.  `g,h` are probabilities of retaining
the pre-copy sign.  `s` is the site-3 ratio of late weight to retained
early weight.  All divisions below are real divisions. The bounds and
nonvanishing conditions used with them are proved separately.
-/

noncomputable section

namespace Near.Construction

def g (B : ℝ) : ℝ := (1 - B) / (43/49)
def J (B : ℝ) : ℝ := 1 - 6/7 * g B
def T (p B : ℝ) : ℝ := 43/49 + 6/7 * B + p
def N (p B : ℝ) : ℝ := 144/245 * J B + 9/10 * T p B
def h (p B : ℝ) : ℝ := T p B / N p B
def k (p B : ℝ) : ℝ := 144/245 * (1 + g B * p) / N p B
def X (p B : ℝ) : ℝ := 1 + 198/49 * h p B
def Z (p B : ℝ) : ℝ := (18 * h p B - 13) / 7
def s (p B : ℝ) : ℝ := (B - 480/7 * p) / (k p B * X p B - B)
def F (p B : ℝ) : ℝ :=
  p + 43/49 - B - s p B / (1 + s p B) * k p B * Z p B

/-- The certificate consumed by the algebraic part of the proof. -/
structure Root (p B : ℝ) : Prop where
  p0 : 0 < p
  p1 : p ≤ 1/100
  b0 : 4/5 ≤ B
  b1 : B ≤ 9/10
  g0 : 11/100 < g B
  g1 : g B < 23/100
  h0 : 4/5 < h p B
  h1 : h p B < 17/20
  k0 : 7/25 < k p B
  k1 : k p B < 1/3
  s0 : 1/7 < s p B
  s1 : s p B < 5
  npos : 0 < N p B
  denom : 0 < k p B * X p B - B
  zero : F p B = 0

end Near.Construction
