import Three.Geometry

/-!
# Which channel bounds fix the reference rate?

For an outsider with unit gain in magnitude, retention cannot decrease.
For an always-early member, copying cannot decrease. Two opposing bounds
fix the scale on a branch. A separate inequality rules out a recipient
switch at a saturated outsider with a positive copy probability.
-/

noncomputable section
namespace Three.Geo

variable {i j : Site} {p q : World}

lemma reverse (h : p.Same q) : q.Same p := by
  refine ⟨h.ba.symm, h.bb.symm, h.k.symm, ?_, ?_, h.shared.symm, ?_⟩
  · exact ⟨h.sa.mem.symm, h.sa.neg.symm, h.sa.alpha.symm, h.sa.rho.symm⟩
  · exact ⟨h.sb.mem.symm, h.sb.neg.symm, h.sb.alpha.symm, h.sb.rho.symm⟩
  · intro e
    have u := h.pinned (h.shared.trans e)
    exact ⟨u.x.symm, u.ra.symm, u.rb.symm, u.ta.symm, u.tb.symm⟩

lemma member_zero (hi : i.Valid) (hj : j.Valid) (h : i.Same j) (m : i.mem = true) :
    i.t = 0 ↔ j.t = 0 := by
  have n := h.mem.symm.trans m
  have he := h.rho
  simp only [Site.rho, m, n, if_true] at he
  have zi : i.d * i.t / (1 - i.t) = 0 ↔ i.t = 0 := by
    simp [div_eq_zero_iff, hi.d0.ne', (sub_pos.mpr hi.t1).ne']
  have zj : j.d * j.t / (1 - j.t) = 0 ↔ j.t = 0 := by
    simp [div_eq_zero_iff, hj.d0.ne', (sub_pos.mpr hj.t1).ne']
  rw [← zi, ← zj, he]

lemma member_bound (hi : i.Valid) (hj : j.Valid) (h : i.Same j)
    (m : i.mem = true) (early : i.c = 0) : i.t ≤ j.t := by
  have n := h.mem.symm.trans m
  have ha := h.alpha
  have he := h.rho
  simp only [Site.rho, Site.alpha, m, n, early, if_true] at he ha
  have hd : j.d ≤ i.d := by linarith only [ha, hj.c0]
  have hle : i.d * i.t / (1 - i.t) ≤ i.d * j.t / (1 - j.t) := by
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hj.t0)
      (sub_pos.mpr hj.t1).le
  rw [div_le_div_iff₀ (sub_pos.mpr hi.t1) (sub_pos.mpr hj.t1)] at hle
  apply le_of_mul_le_mul_left _ hi.d0
  linarith only [hle]

lemma outsider_bound (hj : j.Valid) (h : i.Same j) (m : i.mem = false)
    (unit : i.c + i.d = 1) : i.ret ≤ j.ret := by
  have n := h.mem.symm.trans m
  have ha := h.alpha
  have he := h.rho
  simp only [Site.rho, Site.alpha, m, n, Bool.false_eq_true, if_false] at he ha
  have hd : j.d ≤ i.d := by linarith only [ha, hj.cap, unit]
  apply le_of_mul_le_mul_left _ (hj.d0.trans_le hd)
  rw [he]
  exact mul_le_mul_of_nonneg_right hd (ret_pos hj).le

lemma branch_copy_lt (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (hb' : q.b.t = 0) (hx : p.x < q.x) : q.a.t < p.a.t := by
  have hh := copy_lt (p.a.B p.x) (gap_pos hp hb) hp.x0 hx hq.x1
  rwa [copy_at hp hb, h.ba, same_gap h, copy_at hq hb'] at hh

lemma branch_stay_lt (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (hb' : q.b.t = 0) (hx : p.x < q.x) : q.a.ret < p.a.ret := by
  have hh := stay_lt (p.a.B p.x) (gap_pos hp hb) hp.x0 hx
  rwa [stay_at hp hb, h.ba, same_gap h, stay_at hq hb'] at hh

lemma branch_ordinary_gt (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (hb' : q.b.t = 0) (hx : p.x < q.x) : p.b.ret < q.b.ret := by
  have hh : 0 < p.b.B p.x := by rw [ordinary_B hb]; exact mul_pos hp.x0 hp.vb.r0
  have hr := ordinary_lt hh hp.x0 hx
  rw [ordinary_at hp hb, h.bb, ordinary_at hq hb'] at hr
  simpa [Site.ret, hb, hb'] using sub_lt_sub_left hr 1

lemma lock (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (hb' : q.b.t = 0) (below : p.b.ret ≤ q.b.ret)
    (above : p.a.t ≤ q.a.t ∨ p.a.ret ≤ q.a.ret) : p.Physical q := by
  apply fixed hp hq h hb hb'
  rcases lt_trichotomy p.x q.x with hx | hx | hx
  · rcases above with ht | hr
    · exact (ht.not_gt (branch_copy_lt hp hq h hb hb' hx)).elim
    · exact (hr.not_gt (branch_stay_lt hp hq h hb hb' hx)).elim
  · exact hx
  · exact (below.not_gt (branch_ordinary_gt hq hp (reverse h) hb' hb hx)).elim

/-- A positively copied site cannot become ordinary without losing retention.
This polynomial test avoids assuming a feasible zero-copy endpoint. -/
lemma switch_zero (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (ha' : q.a.t = 0) (keep : p.a.ret ≤ q.a.ret) : p.a.t = 0 := by
  by_contra hn
  have ht := lt_of_le_of_ne hp.va.t0 (Ne.symm hn)
  have strict : p.b.B p.x * (1 - p.a.ret) ^ 2 < p.k * p.a.B p.x := by
    have he : p.k * p.a.B p.x - p.b.B p.x * (1 - p.a.ret) ^ 2 =
        p.a.t * (1 - p.a.t) * p.a.r * p.b.r * (1 - p.x) ^ 2 := by
      rw [branch_k hb, ordinary_B hb, Site.B, Site.ret]
      ring
    exact sub_pos.mp (he.symm ▸ mul_pos (mul_pos (mul_pos
      (mul_pos ht (sub_pos.mpr hp.va.t1)) hp.va.r0) hp.vb.r0)
        (pow_pos (sub_pos.mpr hp.x1) 2))
  have weak : q.k * q.a.B q.x ≤ q.b.B q.x * q.a.r ^ 2 := by
    have he : q.b.B q.x * q.a.r ^ 2 - q.k * q.a.B q.x =
        q.a.r ^ 2 * q.b.t * (1 - q.x ^ 2) := by
      rw [World.k, Site.B, Site.B, ha']
      ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg
      (sq_nonneg q.a.r) hq.vb.t0) (sq_room hq.x0 hq.x1).le)
  have hr : q.a.r ≤ 1 - p.a.ret := by
    simp only [Site.ret, ha'] at keep
    unfold Site.ret
    linarith only [keep]
  have hh : 0 < p.b.B p.x := by rw [ordinary_B hb]; exact mul_pos hp.x0 hp.vb.r0
  rw [← h.k, ← h.ba, ← h.bb] at weak
  exact strict.not_ge (weak.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.va.r0.le hr 2) hh.le))

lemma outsiders_branch (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (ra : p.a.ret ≤ q.a.ret) (rb : p.b.ret ≤ q.b.ret) :
    p.Physical q := by
  rcases hq.one with ha' | hb'
  · have ha := switch_zero hp hq h hb ha' ra
    exact flip_physical (lock (flip_valid hp) (flip_valid hq) (flip_same h)
      ha ha' ra (Or.inr rb))
  · exact lock hp hq h hb hb' rb (Or.inr ra)

lemma mixed (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (ma : p.a.mem = true) (mb : p.b.mem = false) (pos : 0 < p.a.t)
    (early : p.a.c = 0) (unit : p.b.c + p.b.d = 1) : p.Physical q := by
  have ha' := mt (member_zero hp.va hq.va h.sa ma).mpr pos.ne'
  exact lock hp hq h (hp.one.resolve_left pos.ne') (hq.one.resolve_left ha')
    (outsider_bound hq.vb h.sb mb unit) (Or.inl (member_bound hp.va hq.va h.sa ma early))

lemma unique (hp : p.Valid) (hc : Criterion p) (hq : q.Valid) (h : p.Same q) :
    p.Physical q := by
  rcases hc with hs | ⟨ma, mb, ha, hb⟩ | ⟨ma, mb, ht, he, hu⟩ |
    ⟨ma, mb, ht, he, hu⟩ | ⟨ma, mb, ua, ub⟩
  · exact h.pinned hs
  · have ha' := (member_zero hp.va hq.va h.sa ma).mp ha
    have hb' := (member_zero hp.vb hq.vb h.sb mb).mp hb
    apply fixed hp hq h hb hb'
    rcases lt_trichotomy p.x q.x with hx | hx | hx
    · exact ((ha.trans ha'.symm).not_gt (branch_copy_lt hp hq h hb hb' hx)).elim
    · exact hx
    · exact ((ha'.trans ha.symm).not_gt (branch_copy_lt hq hp (reverse h) hb' hb hx)).elim
  · exact mixed hp hq h ma mb ht he hu
  · exact flip_physical (mixed (flip_valid hp) (flip_valid hq) (flip_same h) mb ma ht he hu)
  · have ra := outsider_bound hq.va h.sa ma ua
    have rb := outsider_bound hq.vb h.sb mb ub
    rcases hp.one with ha | hb
    · exact flip_physical (outsiders_branch (flip_valid hp) (flip_valid hq)
        (flip_same h) ha rb ra)
    · exact outsiders_branch hp hq h hb ra rb

end Three.Geo
