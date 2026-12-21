import Three.Geometry

/-!
# Retuning an oriented channel

For proposed copy probability `t` and retention `l`, `room i t l` is a
bound on the invariant `i.rho`. The division-free test is
`i.rho ≤ room i t l`. A member must also keep its zero or nonzero
copy status. The construction keeps the original reading orientation.
-/

noncomputable section
namespace Three.Geo

variable {i : Site} {r t l : ℝ}

def room (i : Site) (t l : ℝ) : ℝ :=
  if i.mem then (i.c + i.d + i.rho) * t else (1 - i.c) * l

lemma outsider_rho (m : i.mem = false) : i.rho = i.d * i.ret := by
  simp [Site.rho, m]

lemma member_rho (m : i.mem = true) : i.rho = i.d * i.t / (1 - i.t) := by
  simp [Site.rho, m]

lemma member_room (hi : i.Valid) (m : i.mem = true) :
    room i i.t i.ret = i.rho + i.c * i.t := by
  rw [room, if_pos m]
  have e : i.rho * (1 - i.t) = i.d * i.t := by
    rw [member_rho m, div_mul_cancel₀ _ (sub_pos.mpr hi.t1).ne']
  linarith only [e]

lemma outsider_room (m : i.mem = false) :
    room i i.t i.ret = i.rho + (1 - (i.c + i.d)) * i.ret := by
  simp only [room, m, Bool.false_eq_true, if_false, outsider_rho m]
  ring

lemma enough (hi : i.Valid) (ht : i.t ≤ t) (hl : i.ret ≤ l) : i.rho ≤ room i t l := by
  apply le_trans (b := room i i.t i.ret)
  · cases m : i.mem with
    | true =>
      rw [member_room hi m]
      exact le_add_of_nonneg_right (mul_nonneg hi.c0 hi.t0)
    | false =>
      rw [outsider_room m]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hi.cap) (ret_pos hi).le)
  · cases m : i.mem with
    | true =>
      have hr : 0 ≤ i.rho := by
        rw [member_rho m]
        exact div_nonneg (mul_nonneg hi.d0.le hi.t0) (sub_pos.mpr hi.t1).le
      simp only [room, m, if_true]
      exact mul_le_mul_of_nonneg_left ht (add_nonneg (add_nonneg hi.c0 hi.d0.le) hr)
    | false =>
      simp only [room, m, Bool.false_eq_true, if_false]
      exact mul_le_mul_of_nonneg_left hl (by linarith only [hi.d0, hi.cap])

lemma outsider_slack (hi : i.Valid) (m : i.mem = false) (low : i.c + i.d < 1) :
    i.rho < room i i.t i.ret := by
  rw [outsider_room m]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr low) (ret_pos hi))

lemma member_slack (hi : i.Valid) (m : i.mem = true) (late : 0 < i.c) (pos : 0 < i.t) :
    i.rho < room i i.t i.ret := by
  rw [member_room hi m]
  exact lt_add_of_pos_right _ (mul_pos late pos)

/-- Existence of a feasible channel at prescribed new physical rates. -/
lemma tune (hi : i.Valid) (r0 : 0 < r) (r1 : r < 1) (t0 : 0 ≤ t) (t1 : t < 1)
    (status : i.mem = true → (i.t = 0 ↔ t = 0))
    (fit : i.rho ≤ room i t ((1 - t) * (1 - r))) :
    ∃ j : Site, j.Valid ∧ i.Same j ∧ j.r = r ∧ j.t = t := by
  cases m : i.mem with
  | false =>
    let l := (1 - t) * (1 - r)
    have hl : 0 < l := mul_pos (sub_pos.mpr t1) (sub_pos.mpr r1)
    have hr : 0 < i.rho := by rw [outsider_rho m]; exact mul_pos hi.d0 (ret_pos hi)
    have hd : i.rho / l ≤ 1 - i.c := by
      apply (div_le_iff₀ hl).mpr
      simpa [room, m, l] using fit
    refine ⟨⟨r, t, i.c, i.rho / l, i.mem, i.neg⟩,
      ⟨r0, r1, t0, t1, hi.c0, div_pos hr hl, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
    · change i.c + i.rho / l ≤ 1
      linarith only [hd]
    · simp [Site.alpha, m]
    · change i.rho = if i.mem then _ else i.rho / l * l
      rw [if_neg (by simp [m]), div_mul_cancel₀ _ hl.ne']
  | true =>
    by_cases hz : i.t = 0
    · refine ⟨{i with r := r}, ⟨r0, r1, hi.t0, hi.t1, hi.c0, hi.d0, hi.cap⟩,
        ⟨rfl, rfl, rfl, ?_⟩, rfl, hz.trans ((status m).mp hz).symm⟩
      simp [Site.rho, m]
    have hp := lt_of_le_of_ne hi.t0 (Ne.symm hz)
    have htp := lt_of_le_of_ne t0 (Ne.symm (mt (status m).mpr hz))
    have hr : 0 < i.rho := by
      rw [member_rho m]
      exact div_pos (mul_pos hi.d0 hp) (sub_pos.mpr hi.t1)
    let d := i.rho * (1 - t) / t
    have hd : 0 < d := div_pos (mul_pos hr (sub_pos.mpr t1)) htp
    have hc : 0 ≤ i.c + i.d - d := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ htp).mpr
      rw [room, if_pos m] at fit
      linarith only [fit]
    refine ⟨⟨r, t, i.c + i.d - d, d, i.mem, i.neg⟩,
      ⟨r0, r1, t0, t1, hc, hd, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
    · change i.c + i.d - d + d ≤ 1
      rw [sub_add_cancel]
      exact hi.cap
    · simp [Site.alpha, m]
    · change i.rho = if i.mem then d * t / (1 - t) else _
      rw [if_pos m]
      unfold d
      rw [div_mul_cancel₀ _ htp.ne', mul_div_cancel_right₀ _ (sub_pos.mpr t1).ne']

end Three.Geo
