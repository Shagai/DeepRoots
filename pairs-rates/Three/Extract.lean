import Three.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the grouping and the recoverable channel summaries from pairs

Pairs determine membership, orientation, alpha, rho and M even with unknown reversals. The
strictly positive final determinant separates the member correction from
the ordinary loading. This part needs no fourth-order information.
-/

noncomputable section
namespace Three
namespace Inverse

variable {p q : World} {i j : Site} {x z k h : ℝ}

lemma Bpos (hi : i.Valid) (hx : 0 < x) : 0 < i.B x :=
  add_pos_of_nonneg_of_pos hi.t0 (mul_pos (mul_pos (sub_pos.mpr hi.t1) hx) hi.r0)

lemma det_pos (hp : p.Valid) : 0 < p.k - p.a.B p.x * p.b.B p.x := by
  have he : p.k - p.a.B p.x * p.b.B p.x =
      (1 - p.a.t) * (1 - p.b.t) * p.a.r * p.b.r * (1 - p.x ^ 2) := by
    rcases hp.one with ha | hb
    · simp only [World.k, Site.B, ha]
      ring
    · simp only [World.k, Site.B, hb]
      ring
  rw [he]
  have hs : 0 < 1 - p.x ^ 2 := by nlinarith [hp.x1, mul_lt_mul_of_pos_left hp.x1 hp.x0]
  exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hp.va.t1)
    (sub_pos.mpr hp.vb.t1)) hp.va.r0) hp.vb.r0) hs

lemma outside_pos (hi : i.Valid) (h : i.mem = false) : 0 < i.rho := by
  simp only [Site.rho, h, Bool.false_eq_true, if_false, Site.ret]
  exact mul_pos hi.d0 (mul_pos (sub_pos.mpr hi.t1) (sub_pos.mpr hi.r1))

lemma own_pos (hi : i.Valid) (hx : 0 < x) : 0 < i.V + i.lam * i.B x := by
  cases hm : i.mem with
  | false =>
    have hρ := outside_pos hi hm
    simpa [Site.V, Site.lam, Site.alpha, hm] using add_pos_of_nonneg_of_pos hi.c0 hρ
  | true =>
    have he : i.V + i.lam * i.B x = i.c + i.d * (1 - i.t + i.t * x * i.r) := by
      simp only [Site.V, Site.lam, Site.alpha, Site.rho, Site.B, hm, if_true]
      have hne := ne_of_gt (sub_pos.mpr hi.t1)
      field_simp
      ring
    rw [he]
    exact add_pos_of_nonneg_of_pos hi.c0 (mul_pos hi.d0
      (add_pos_of_pos_of_nonneg (sub_pos.mpr hi.t1)
        (mul_nonneg (mul_nonneg hi.t0 hx.le) hi.r0.le)))

lemma S_ne (i : Site) : i.S ≠ 0 := by cases h : i.neg <;> simp [Site.S, h]

lemma neg_iff (hi : i.Valid) (hx : 0 < x) : i.neg = true ↔ i.A x < 0 := by
  have ha := own_pos hi hx
  cases hn : i.neg
  · simp [Site.A, Site.S, hn, not_lt.mpr ha.le]
  · simp only [Site.A, Site.S, hn, if_true, neg_mul, one_mul, neg_lt_zero, ha]

lemma mem_iff (hi : i.Valid) : i.mem = true ↔ i.V ≤ i.alpha := by
  cases hm : i.mem with
  | true =>
    have he : 0 ≤ i.rho := by
      simp only [Site.rho, hm, if_true]
      exact div_nonneg (mul_nonneg hi.d0.le hi.t0) (sub_pos.mpr hi.t1).le
    simp [Site.V, hm, he]
  | false => simp [Site.V, hm, outside_pos hi hm]

lemma separate (i : Site) (x k h : ℝ) :
    i.B x * i.O k h - i.L x * k = i.S * i.lam * (k - i.B x * h) := by
  unfold Site.O Site.L
  ring

theorem site {h' k' : ℝ} (hi : i.Valid) (hj : j.Valid) (hx : 0 < x) (hz : 0 < z)
    (he : 0 < k - i.B x * h) (hb : i.B x = j.B z) (hk : k = k') (hh : h = h')
    (ha : i.A x = j.A z) (hl : i.L x = j.L z) (ho : i.O k h = j.O k' h') :
    i.Same j := by
  have hn : i.neg = j.neg := by
    apply Bool.eq_iff_iff.mpr
    rw [neg_iff hi hx, neg_iff hj hz, ha]
  have hs : i.S = j.S := by rw [Site.S, Site.S, hn]
  have hlam : i.lam = j.lam := by
    apply mul_left_cancel₀ (S_ne i)
    apply mul_right_cancel₀ (ne_of_gt he)
    rw [← separate, ho, hl, hb, hh, hk, hs, separate]
  have hu : i.U = j.U := by
    unfold Site.L at hl
    rw [hs, hlam, hb] at hl
    exact mul_right_cancel₀ (ne_of_gt (Bpos hj hz))
      (sub_left_inj.mp (mul_left_cancel₀ (S_ne j) hl))
  have hv : i.V = j.V := by
    unfold Site.A at ha
    rw [hs, hlam, hb] at ha
    exact add_right_cancel (mul_left_cancel₀ (S_ne j) ha)
  have hal : i.alpha = j.alpha := by
    unfold Site.U at hu
    rw [hlam] at hu
    exact add_right_cancel hu
  have hm : i.mem = j.mem := by
    apply Bool.eq_iff_iff.mpr
    rw [mem_iff hi, mem_iff hj, hal, hv]
  refine ⟨hm, hn, hal, ?_⟩
  cases e : j.mem
  · simp [Site.V, hm, e, hal] at hv
    exact hv
  · simpa [Site.lam, hm, e] using hlam

lemma site_S (h : i.Same j) : i.S = j.S := by rw [Site.S, Site.S, h.neg]
lemma site_lam (h : i.Same j) : i.lam = j.lam := by rw [Site.lam, Site.lam, h.mem, h.rho]
lemma site_U (h : i.Same j) : i.U = j.U := by rw [Site.U, Site.U, h.alpha, site_lam h]
lemma site_V (h : i.Same j) : i.V = j.V := by rw [Site.V, Site.V, h.mem, h.alpha, h.rho]

lemma sites (hp : p.Valid) (hq : q.Valid) (e : PairEq p q) : p.a.Same q.a ∧ p.b.Same q.b := by
  have h := det_pos hp
  refine ⟨site hp.va hq.va hp.x0 hq.x0 h e.ba e.k e.bb e.aa e.la e.oa, ?_⟩
  rw [mul_comm (p.a.B p.x)] at h
  exact site hp.vb hq.vb hp.x0 hq.x0 h e.bb e.k e.ba e.ab e.lb e.ob

lemma recover_M (hp : p.Valid) (hq : q.Valid) (e : PairEq p q) : p.M = q.M := by
  obtain ⟨a, b⟩ := sites hp hq e
  have h := e.yy
  unfold World.YY at h
  rw [site_S a, site_S b, site_U a, site_U b, site_lam a, site_lam b, e.ba, e.bb, e.k] at h
  exact add_left_cancel (mul_left_cancel₀ (mul_ne_zero (S_ne _) (S_ne _)) h)

lemma shared_iff (hp : p.Valid) : p.shared = true ↔ 0 < p.M := by
  have h := mul_pos (mul_pos (mul_pos hp.va.d0 hp.va.r0) hp.vb.d0) hp.vb.r0
  cases e : p.shared <;> simp [World.M, e, h]

end Inverse

/-- All ten pair products force the two membership flags, the common
outsider flag and both orientation flags, even if physical rates differ. -/
theorem pair_grouping {p q : World} (hp : p.Valid) (hq : q.Valid) (e : PairEq p q) :
    p.a.mem = q.a.mem ∧ p.b.mem = q.b.mem ∧ p.shared = q.shared ∧
    p.a.neg = q.a.neg ∧ p.b.neg = q.b.neg := by
  obtain ⟨a, b⟩ := Inverse.sites hp hq e
  refine ⟨a.mem, b.mem, Bool.eq_iff_iff.mpr ?_, a.neg, b.neg⟩
  rw [Inverse.shared_iff hp, Inverse.shared_iff hq, Inverse.recover_M hp hq e]

end Three
