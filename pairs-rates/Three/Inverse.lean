import Three.Extract

/-!
# A sufficient subset of the observables

Only two mixed fourth products are needed on top of the pair products.
When the outsiders share a source they determine both J values. Else
the remaining products are already fixed by the pairs.
-/

noncomputable section
namespace Three
namespace Inverse

variable {p q : World} {i j : Site} {x : ℝ}

lemma recover_J (hp : p.Valid) (hq : q.Valid) (e : PairEq p q)
    (ra : p.RaYY = q.RaYY) (rb : p.RbYY = q.RbYY) (hs : p.shared = true) :
    p.a.J p.x = q.a.J q.x ∧ p.b.J p.x = q.b.J q.x := by
  obtain ⟨a, b⟩ := sites hp hq e
  have hM := recover_M hp hq e
  have hM0 := ((shared_iff hp).mp hs).ne'
  unfold World.RaYY at ra
  unfold World.RbYY at rb
  rw [site_S a, site_S b, site_V a, site_U b, site_lam a, site_lam b, e.ba, e.bb, e.k, ← hM] at ra
  rw [site_S a, site_S b, site_V b, site_U a, site_lam a, site_lam b, e.ba, e.bb, e.k, ← hM] at rb
  have hn := mul_ne_zero (S_ne q.a) (S_ne q.b)
  exact ⟨mul_left_cancel₀ hM0 (add_left_cancel (mul_left_cancel₀ hn ra)),
    mul_left_cancel₀ hM0 (add_left_cancel (mul_left_cancel₀ hn rb))⟩

lemma min_J (hp : p.Valid) : min (p.a.J p.x) (p.b.J p.x) = p.x := by
  have lo (i : Site) (hi : i.Valid) : p.x ≤ i.J p.x := by
    unfold Site.J
    nlinarith [mul_nonneg hi.t0 (sub_pos.mpr hp.x1).le]
  rcases hp.one with ha | hb
  · have h : p.a.J p.x = p.x := by simp [Site.J, ha]
    rw [h, min_eq_left (lo _ hp.vb)]
  · have h : p.b.J p.x = p.x := by simp [Site.J, hb]
    rw [h, min_eq_right (lo _ hp.va)]

lemma site_rates (hi : i.Valid) (hx : 0 < x) (hx1 : x < 1)
    (hj : i.J x = j.J x) (hb : i.B x = j.B x) : i.r = j.r ∧ i.t = j.t := by
  have ht : i.t = j.t := by
    apply mul_right_cancel₀ (sub_pos.mpr hx1).ne'
    unfold Site.J at hj
    linarith
  rw [Site.B, Site.B, ← ht] at hb
  exact ⟨mul_left_cancel₀ (mul_pos (sub_pos.mpr hi.t1) hx).ne' (add_left_cancel hb), ht⟩

lemma pin (hp : p.Valid) (hq : q.Valid) (e : PairEq p q)
    (ra : p.RaYY = q.RaYY) (rb : p.RbYY = q.RbYY) (hs : p.shared = true) :
    p.Physical q := by
  obtain ⟨ja, jb⟩ := recover_J hp hq e ra rb hs
  have hx : p.x = q.x := by rw [← min_J hp, ja, jb, min_J hq]
  have ba := e.ba
  have bb := e.bb
  rw [← hx] at ja jb ba bb
  obtain ⟨ar, at'⟩ := site_rates hp.va hp.x0 hp.x1 ja ba
  obtain ⟨br, bt⟩ := site_rates hp.vb hp.x0 hp.x1 jb bb
  exact ⟨hx, ar, br, at', bt⟩

lemma outside_d (hi : i.Valid) (hm : i.mem = false) (e : i.Same j)
    (hr : i.r = j.r) (ht : i.t = j.t) : i.d = j.d := by
  have he := e.rho
  simp only [Site.rho, Site.ret, ← e.mem, hm, Bool.false_eq_true, if_false, ← hr, ← ht] at he
  exact mul_right_cancel₀ (mul_pos (sub_pos.mpr hi.t1) (sub_pos.mpr hi.r1)).ne' he

lemma corrections (hp : p.Valid) (h : p.Same q) :
    p.M = q.M ∧ p.M * p.a.J p.x = q.M * q.a.J q.x ∧
    p.M * p.b.J p.x = q.M * q.b.J q.x ∧ p.M * p.Q = q.M * q.Q := by
  cases hs : p.shared with
  | false => simp [World.M, ← h.shared, hs]
  | true =>
    have e := h.pinned hs
    obtain ⟨a, b⟩ := hp.outside hs
    have da := outside_d hp.va a h.sa e.ra e.ta
    have db := outside_d hp.vb b h.sb e.rb e.tb
    simp only [World.M, World.Q, Site.J, da, db, e.x, e.ra, e.rb, e.ta, e.tb, h.shared, and_self]

theorem restore (hp : p.Valid) (h : p.Same q) : EqualMoments p q := by
  obtain ⟨m, ma, mb, mq⟩ := corrections hp h
  refine ⟨⟨h.ba, h.bb, h.k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Site.A, Site.L, Site.O, Site.C, World.YY, World.RaYY, World.RbYY,
      World.abYY, site_S h.sa, site_S h.sb, site_U h.sa, site_U h.sb, site_V h.sa,
      site_V h.sb, site_lam h.sa, site_lam h.sb, h.ba, h.bb, h.k]
  · rw [m]
  · rw [ma]
  · rw [mb]
  · rw [mq]

end Inverse

/-- These two fourth products together with the pairs always suffice. -/
theorem twelve_iff_same {p q : World} (hp : p.Valid) (hq : q.Valid) :
    (PairEq p q ∧ p.RaYY = q.RaYY ∧ p.RbYY = q.RbYY) ↔ p.Same q := by
  constructor
  · rintro ⟨e, ra, rb⟩
    obtain ⟨a, b⟩ := Inverse.sites hp hq e
    exact ⟨e.ba, e.bb, e.k, a, b, (pair_grouping hp hq e).2.2.1, Inverse.pin hp hq e ra rb⟩
  · intro h
    have e := Inverse.restore hp h
    exact ⟨e.toPairEq, e.ra, e.rb⟩

theorem moments_iff_same {p q : World} (hp : p.Valid) (hq : q.Valid) :
    EqualMoments p q ↔ p.Same q :=
  ⟨fun e ↦ (twelve_iff_same hp hq).mp ⟨e.toPairEq, e.ra, e.rb⟩, Inverse.restore hp⟩

/-- Without a shared outsider source, the pairs fix the entire moment table. -/
theorem outside_shared_sufficiency {p q : World} (hp : p.Valid) (hq : q.Valid)
    (hs : p.shared = false) (e : PairEq p q) : EqualMoments p q := by
  obtain ⟨a, b⟩ := Inverse.sites hp hq e
  exact Inverse.restore hp ⟨e.ba, e.bb, e.k, a, b, (pair_grouping hp hq e).2.2.1,
    fun h ↦ by rw [hs] at h; contradiction⟩

end Three
