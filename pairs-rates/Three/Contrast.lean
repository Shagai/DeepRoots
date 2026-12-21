import Three.Coordinate

/-!
# A single linear combination

The fixed-coordinate obstruction is specific to individual square-free
products. The difference of two fourth moments suffices. A draw of the
contrast uses all five coordinates.
-/

noncomputable section
namespace Three
open Draw

def contrast (m : Law) : ℝ :=
  measure m signT signT unitT signT signT - measure m signT unitT signT signT signT

namespace Contrast
variable {p q : World}

def delta (p : World) : ℝ := p.a.J p.x - p.b.J p.x

lemma read (hp : p.Valid) : contrast (experiment p) = p.RaYY - p.RbYY :=
  congrArg₂ (· - ·) (Coordinate.read hp .siteB) (Coordinate.read hp .siteA)

lemma recover (hp : p.Valid) (hq : q.Valid) (e : PairEq p q)
    (hm : contrast (experiment p) = contrast (experiment q)) (hs : p.shared = true) :
    delta p = delta q := by
  obtain ⟨a, b⟩ := Inverse.sites hp hq e
  rw [read hp, read hq] at hm
  unfold World.RaYY World.RbYY at hm
  have m := Inverse.recover_M hp hq e
  rw [Inverse.site_S a, Inverse.site_S b, Inverse.site_U a, Inverse.site_U b,
    Inverse.site_V a, Inverse.site_V b, Inverse.site_lam a, Inverse.site_lam b,
    e.ba, e.bb, e.k, ← m] at hm
  rw [← mul_sub, ← mul_sub] at hm
  have h := mul_left_cancel₀ (mul_ne_zero (Inverse.S_ne q.a) (Inverse.S_ne q.b)) hm
  apply mul_left_cancel₀ ((Inverse.shared_iff hp).mp hs).ne'
  unfold delta
  linarith

lemma ordinary (hp : p.Valid) (hd : 0 ≤ delta p) : p.b.t = 0 := by
  rcases hp.one with a|b
  · by_contra hn
    have t := lt_of_le_of_ne hp.vb.t0 (Ne.symm hn)
    unfold delta Site.J at hd
    rw [a] at hd
    nlinarith [mul_pos t (sub_pos.mpr hp.x1)]
  · exact b

lemma quadratic (hb : p.b.t = 0) :
    p.k * p.x^2 + delta p * p.b.B p.x * (1+p.x) = p.a.B p.x * p.b.B p.x := by
  unfold delta Site.J World.k Site.B
  rw [hb]
  ring

lemma nonnegative_branch (hp : p.Valid) (hq : q.Valid)
    (ba : p.a.B p.x = q.a.B q.x) (bb : p.b.B p.x = q.b.B q.x)
    (k : p.k = q.k) (d : delta p = delta q) (hd : 0 ≤ delta p) : p.Physical q := by
  have pb := ordinary hp hd
  have qb := ordinary hq (d ▸ hd)
  have e := quadratic qb
  rw [← k, ← d, ← bb, ← ba] at e
  have kp : 0 < p.k := by
    have f := mul_pos (Inverse.Bpos hp.va hp.x0) (Inverse.Bpos hp.vb hp.x0)
    linarith [Inverse.det_pos hp]
  have u := mul_pos kp (add_pos hp.x0 hq.x0)
  have v := mul_nonneg hd (Inverse.Bpos hp.vb hp.x0).le
  have hx : p.x = q.x := by
    apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg u v).ne'
    linarith [quadratic pb]
  have jb : p.b.J p.x = q.b.J p.x := by simp [Site.J, pb, qb]
  unfold delta at d
  rw [← hx, ← jb] at d
  rw [← hx] at ba bb
  obtain ⟨ra, ta⟩ := Inverse.site_rates hp.va hp.x0 hp.x1 (sub_left_inj.mp d) ba
  obtain ⟨rb, tb⟩ := Inverse.site_rates hp.vb hp.x0 hp.x1 jb bb
  exact ⟨hx, ra, rb, ta, tb⟩

lemma flip_delta (p : World) : delta (Geo.flip p) = - delta p := by
  simp [delta, Geo.flip]

lemma inverse (hp : p.Valid) (hq : q.Valid) (e : PairEq p q)
    (d : delta p = delta q) : p.Physical q := by
  rcases le_total 0 (delta p) with h|h
  · exact nonnegative_branch hp hq e.ba e.bb e.k d h
  · have hf := nonnegative_branch (Geo.flip_valid hp) (Geo.flip_valid hq) e.bb e.ba
      (by rw [Geo.flip_k, Geo.flip_k, e.k]) (by rw [flip_delta, flip_delta, d])
      (by rw [flip_delta]; exact neg_nonneg.mpr h)
    exact ⟨hf.x, hf.rb, hf.ra, hf.tb, hf.ta⟩

end Contrast

theorem contrast_suffices {p q : World} (hp : p.Valid) (hq : q.Valid) :
    experiment p = experiment q ↔ ThroughTwo (experiment p) (experiment q) ∧
      contrast (experiment p) = contrast (experiment q) := by
  constructor
  · intro e
    rw [e]
    exact ⟨fun _ _ _ _ _ _ ↦ rfl, rfl⟩
  · rintro ⟨h, m⟩
    have e := from_pairs hp hq h
    obtain ⟨a, b⟩ := Inverse.sites hp hq e
    apply (law_iff hp hq).mpr
    exact ⟨e.ba, e.bb, e.k, a, b, (pair_grouping hp hq e).2.2.1,
      fun hs ↦ Contrast.inverse hp hq e (Contrast.recover hp hq e m hs)⟩

end Three
