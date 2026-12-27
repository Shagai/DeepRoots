import Paired

/-!
# A timing constraint from two equal local summaries

Here `i` and `j` describe the same site in two explanations. The scalar
`k = i.s / j.s` is a retention ratio. The fields `i.k` and `j.k` are mean
products of errors. Equality of the six summary components rescales the
early marginals and the discordance. Write `h₁ = tilt k i.u₁`,
`h₂ = tilt k i.u₂` and `z = tilt k i.d`.
When timing is independent in the first explanation, a signed identity
links the change in retention to timing covariance in the second.
-/

noncomputable section
namespace Paired.Stability

/-- The smaller of the two marginal timing probabilities. -/
def small (u : ℝ) := min u (1-u)

/-- Bound on the absolute covariance relative to the smallest product cell. -/
def departure (j : Site) (ε : ℝ) : Prop :=
  |j.p - j.u₁*j.u₂| ≤ ε * small j.u₁ * small j.u₂

/-- The largest early probability across both readings and explanations. -/
def largest (i j : Site) := max (max i.u₁ i.u₂) (max j.u₁ j.u₂)

private def tilt (k u : ℝ) := 1 + (k - 1) * u
private def discord (u w : ℝ) := u + w - 2 * u * w

private lemma rescale {s t k q q' u v : ℝ}
    (ht : 0 < t) (hq : q ≠ 0) (ratio : k * t = s)
    (gain : q' = q * tilt k u) (same : s * q * u = t * q' * v) :
    tilt k u * v = k * u := by
  apply mul_left_cancel₀ (mul_ne_zero ht.ne' hq)
  rw [gain, ← ratio] at same
  linear_combination -same

private lemma complement {k u v : ℝ} (h : tilt k u * v = k * u) :
    tilt k u * (1 - v) = 1 - u := by
  rw [mul_sub, h, mul_one, tilt]
  ring

private lemma gap (k u w : ℝ) :
    tilt k (discord u w) - tilt k u * tilt k w = (1 - k^2) * u * w := by
  unfold tilt discord
  ring

private lemma discord_rescale {k u w v y : ℝ}
    (a : tilt k u * v = k * u) (b : tilt k w * y = k * w) :
    tilt k u * tilt k w * discord v y = k * discord u w := by
  calc
    _ = tilt k u * v * (tilt k w * (1 - y)) +
        tilt k w * y * (tilt k u * (1 - v)) := by unfold discord; ring
    _ = _ := by rw [a, b, complement a, complement b]; unfold discord; ring

/-- Eliminate both marginal rescalings before taking absolute values.
Here `c` is the covariance in the second timing table. -/
private lemma signed {k u w v y c : ℝ} (hk : 0 < k)
    (a : tilt k u * v = k * u) (b : tilt k w * y = k * w)
    (joint : tilt k (discord u w) * (discord v y - 2 * c) = k * discord u w) :
    (1 - k^2) * discord u w * v * y = 2 * (k * tilt k (discord u w)) * c := by
  have prod := discord_rescale a b
  have cross : discord u w * v * y = k * u * w * discord v y := by
    apply mul_left_cancel₀ hk.ne'
    calc
      _ = (k * discord u w) * v * y := by ring
      _ = (tilt k u * v) * (tilt k w * y) * discord v y := by rw [← prod]; ring
      _ = _ := by rw [a, b]; ring
  calc
    _ = k * ((1 - k^2) * u * w) * discord v y := by
      linear_combination (1 - k^2) * cross
    _ = _ := by
      rw [← gap]
      linear_combination k * (joint - prod)

private lemma small_pos {u : ℝ} (a : 0 < u) (b : u < 1) : 0 < small u :=
  lt_min a (sub_pos.mpr b)

private lemma discord_bounds {u w : ℝ} (a : 0 < u) (b : u < 1)
    (c : 0 < w) (d : w < 1) :
    small u ≤ discord u w ∧ small w ≤ discord u w ∧ discord u w ≤ 1 := by
  have lower {x y : ℝ} (hy : 0 < y) (hy' : y < 1) : small x ≤ discord x y := by
    calc
      small x = small x * (1 - y) + small x * y := by ring
      _ ≤ x * (1 - y) + (1 - x) * y := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left ..) (sub_pos.mpr hy').le)
        (mul_le_mul_of_nonneg_right (min_le_right ..) hy.le)
      _ = _ := by unfold discord; ring
  refine ⟨lower c d, ?_, ?_⟩
  · rw [show discord u w = discord w u by unfold discord; ring]
    exact lower a b
  · calc
      discord u w = u * (1 - w) + (1 - u) * w := by unfold discord; ring
      _ ≤ (1 - w) + w := add_le_add (mul_le_of_le_one_left (sub_pos.mpr d).le b.le)
        (mul_le_of_le_one_left c.le (sub_le_self _ a.le))
      _ = 1 := sub_add_cancel ..

private lemma tilt_pos {k u : ℝ} (hk : 0 < k) (a : 0 < u) (b : u ≤ 1) :
    0 < tilt k u := by
  rw [show tilt k u = (1 - u) + k * u by unfold tilt; ring]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (mul_pos hk a)

/-- Both retention orders use the same cancellation of the smallest product cell. -/
private lemma cancel_cell {W D A X Y v y ε : ℝ} (hW : 0 < W) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hv : 0 < small v) (hy : 0 < small y)
    (left : W * X * small v ≤ D * v) (right : W * Y * small y ≤ D * y)
    (cap : A * D * v * y ≤ 2 * W * (ε * small v * small y)) :
    A * max X Y ≤ 2 * ε := by
  have bound : W * max X Y * small v * small y ≤ D * v * y := by
    rcases max_choice X Y with h | h <;> rw [h]
    · exact mul_le_mul left (min_le_left ..) hy.le
        (mul_nonneg hD (hv.le.trans (min_le_left ..)))
    · rw [mul_right_comm, mul_right_comm D]
      exact mul_le_mul right (min_le_left ..) hv.le
        (mul_nonneg hD (hy.le.trans (min_le_left ..)))
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hW hv) hy)
  calc
    _ = A * (W * max X Y * small v * small y) := by ring
    _ ≤ A * (D * v * y) := mul_le_mul_of_nonneg_left bound hA
    _ = A * D * v * y := by ring
    _ ≤ _ := cap.trans_eq (by ring)

private lemma shrink {k u v D : ℝ} (hk : 0 < k) (low : k ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (a : tilt k u * v = k * u) (d : small u ≤ D) :
    v ≤ u ∧ k * u * small v ≤ D * v := by
  have h : tilt k u ≤ 1 := add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) hu.le)
  constructor
  · apply (sub_le_sub_iff_left (1 : ℝ)).mp
    rw [← complement a]
    exact mul_le_of_le_one_left (sub_pos.mpr hv').le h
  · have m : tilt k u * small v ≤ small u := by
      rw [small, mul_min_of_nonneg _ _ (tilt_pos hk hu hu'.le).le, a, complement a]
      exact min_le_min (mul_le_of_le_one_left hu.le low) le_rfl
    rw [← a, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (m.trans d) hv.le

private lemma grow {k u v z H D : ℝ} (high : 1 ≤ k) (hu : 0 < u)
    (hv : 0 < v) (hv' : v < 1) (a : tilt k u * v = k * u)
    (hz : 0 < z) (order : z ≤ H) (d : small v ≤ D) :
    u ≤ v ∧ z * v * small v ≤ H * D * v := by
  have h : 1 ≤ tilt k u := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr high) hu.le)
  constructor
  · apply (sub_le_sub_iff_left (1 : ℝ)).mp
    rw [← complement a]
    exact le_mul_of_one_le_left (sub_pos.mpr hv').le h
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul order d (small_pos hv hv').le (hz.le.trans order)) hv.le

/-- With two equal summaries and independent timing in the first explanation,
a relative timing bound in the second controls the retention ratio.
No error factorization is needed for this local comparison. -/
theorem timing_control {i j : Site} {ε : ℝ}
    (hi : i.Bounds) (hj : j.Bounds) (eq : i.summary = j.summary)
    (ht : i.p = i.u₁ * i.u₂) (hk : i.k ≠ 0)
    (hε : 0 ≤ ε) (cap : departure j ε) :
    (1 - (min i.s j.s / max i.s j.s)^2) * largest i j ≤ 2 * ε := by
  let k := i.s / j.s
  have si := Site.s_pos hi
  have sj := Site.s_pos hj
  have pos : 0 < k := div_pos si sj
  have ratio : k * j.s = i.s := div_mul_cancel₀ _ sj.ne'
  obtain ⟨q₁, q₂, q₁₂⟩ := Site.comparison_factors hj eq.symm
  have a := rescale sj hi.q1.ne' ratio q₁ (congrArg Summary.a₁ eq)
  have b := rescale sj hi.q2.ne' ratio q₂ (congrArg Summary.a₂ eq)
  have joint := rescale sj hk ratio q₁₂ (congrArg Summary.V eq)
  have di : i.d = discord i.u₁ i.u₂ := by rw [Site.d, ht, discord]; ring
  have dj : j.d = discord j.u₁ j.u₂ - 2 * (j.p - j.u₁ * j.u₂) := by
    rw [Site.d, discord]
    ring
  rw [di, dj] at joint
  have sign := signed pos a b joint
  obtain ⟨d₁, d₂, dmax⟩ := discord_bounds hi.u10 hi.u11 hi.u20 hi.u21
  have hd := (small_pos hi.u10 hi.u11).trans_le d₁
  have hz := tilt_pos pos hd dmax
  have m₁ := small_pos hj.u10 hj.u11
  have m₂ := small_pos hj.u20 hj.u21
  unfold departure at cap
  rcases le_total i.s j.s with order | order
  · -- The first marginals are at least as large. Use z ≤ 1 in the signed
    -- identity and cancel the smallest cell with W = k and D = i.d.
    have low : k ≤ 1 := (div_le_one sj).mpr order
    have zmax : tilt k (discord i.u₁ i.u₂) ≤ 1 := add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) hd.le)
    obtain ⟨left, p⟩ := shrink pos low hi.u10 hi.u11 hj.u10 hj.u11 a d₁
    obtain ⟨right, q⟩ := shrink pos low hi.u20 hi.u21 hj.u20 hj.u21 b d₂
    rw [min_eq_left order, max_eq_right order, largest, max_eq_left (max_le_max left right)]
    refine cancel_cell pos hd.le (sub_nonneg.mpr (pow_le_one₀ pos.le low)) m₁ m₂ p q ?_
    rw [sign, ← mul_assoc (2 : ℝ) k]
    have h := mul_pos zero_lt_two pos
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans cap) (mul_pos h hz).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.le zmax)
        (mul_nonneg (mul_nonneg hε m₁.le) m₂.le))
  · -- The second marginals are at least as large. Use z ≤ h₁ h₂ and
    -- cancel with W = z and D = k * i.d.
    have high : 1 ≤ k := (one_le_div sj).mpr order
    have zmax : tilt k (discord i.u₁ i.u₂) ≤ tilt k i.u₁ * tilt k i.u₂ := by
      apply le_of_sub_nonpos
      rw [gap]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (one_le_pow₀ high)) hi.u10.le) hi.u20.le
    obtain ⟨e₁, e₂, _⟩ := discord_bounds hj.u10 hj.u11 hj.u20 hj.u21
    obtain ⟨left, p⟩ := grow high hi.u10 hj.u10 hj.u11 a hz zmax e₁
    obtain ⟨right, q⟩ := grow high hi.u20 hj.u20 hj.u21 b hz zmax e₂
    rw [discord_rescale a b] at p q
    rw [min_eq_right order, max_eq_left order, ← inv_div, largest,
      max_eq_right (max_le_max left right)]
    have inv := pow_le_one₀ (inv_pos.mpr pos).le (inv_le_one_of_one_le₀ high) (n := 2)
    refine cancel_cell hz (mul_pos pos hd).le (sub_nonneg.mpr inv) m₁ m₂ p q ?_
    have scale : (1 - (k⁻¹)^2) * k^2 = k^2 - 1 := by
      rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 pos.ne')]
    have factor : (1 - (k⁻¹)^2) * (k * discord i.u₁ i.u₂) * j.u₁ * j.u₂ =
        2 * tilt k (discord i.u₁ i.u₂) * -(j.p - j.u₁ * j.u₂) := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination discord i.u₁ i.u₂ * j.u₁ * j.u₂ * scale - sign
    rw [factor]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans cap) (mul_pos zero_lt_two hz).le

/-- Specialization to a timing-independent explanation and one with
independent errors. The latter restriction only identifies the branch. -/
theorem local_bound {i j : Site} {ε : ℝ}
    (hi : i.Bounds) (hj : j.Bounds) (eq : i.summary = j.summary)
    (ht : i.p = i.u₁ * i.u₂) (hk : i.k ≠ 0)
    (he : j.k = j.q₁ * j.q₂) (hε : 0 ≤ ε) (cap : departure j ε) :
    (1 - (min i.s j.s / max i.s j.s)^2) * largest i j ≤ 2 * ε := by
  have _branch := he
  clear he
  exact timing_control hi hj eq ht hk hε cap

end Paired.Stability
