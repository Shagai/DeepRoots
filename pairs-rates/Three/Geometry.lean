import Three.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single free reference rate on each recipient branch

Interchanging the two nonreference sites lets us designate `a` as the
possible recipient, even if both copy probabilities are zero. In this
coordinate system `b` stays ordinary. Write `B, H` for the two final
products with the reference, and `g = k / H - B` for the positive gap.
-/

noncomputable section
namespace Three.Geo

variable {p q : World} {i : Site} {x y : ℝ}

def flip (p : World) : World := ⟨p.x, p.b, p.a, p.shared⟩

lemma flip_valid (hp : p.Valid) : (flip p).Valid :=
  ⟨hp.x0, hp.x1, hp.vb, hp.va, hp.one.symm, fun h ↦ (hp.outside h).symm⟩

lemma flip_k (p : World) : (flip p).k = p.k := by
  unfold flip World.k
  dsimp
  ring

lemma flip_physical (h : p.Physical q) : (flip p).Physical (flip q) :=
  ⟨h.x, h.rb, h.ra, h.tb, h.ta⟩

lemma flip_same (h : p.Same q) : (flip p).Same (flip q) :=
  ⟨h.bb, h.ba, by rw [flip_k, flip_k, h.k], h.sb, h.sa, h.shared,
    fun e ↦ flip_physical (h.pinned e)⟩

lemma flip_criterion (h : Criterion p) : Criterion (flip p) := by
  rcases h with hs | ⟨a, b, u, v⟩ | ⟨a, b, u, v, w⟩ | ⟨a, b, u, v, w⟩ | ⟨a, b, u, v⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨b, a, v, u⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a, u, v, w⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨b, a, u, v, w⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a, v, u⟩)))

lemma ret_pos (hi : i.Valid) : 0 < i.ret :=
  mul_pos (sub_pos.mpr hi.t1) (sub_pos.mpr hi.r1)

lemma sq_room (x0 : 0 < x) (x1 : x < 1) : 0 < 1 - x ^ 2 := by
  nlinarith [mul_lt_mul_of_pos_left x1 x0]

def gap (p : World) : ℝ := p.k / p.b.B p.x - p.a.B p.x

/-- The product (1 − t)r at the designated recipient. -/
def pull (g x : ℝ) : ℝ := g * x / (1 - x ^ 2)

def copy (B g x : ℝ) : ℝ := B - pull g x * x
def stay (B g x : ℝ) : ℝ := 1 - B - g * x / (1 + x)
def ordinary (H x : ℝ) : ℝ := H / x

lemma ordinary_B (hb : i.t = 0) (x : ℝ) : i.B x = x * i.r := by
  simp [Site.B, hb]

lemma branch_k (hb : p.b.t = 0) :
    p.k = ((1 - p.a.t) * p.a.r + p.a.t * p.x) * p.b.r := by
  simp only [World.k, hb]
  ring

lemma gap_eq (hp : p.Valid) (hb : p.b.t = 0) :
    gap p = (1 - p.a.t) * p.a.r * (1 - p.x ^ 2) / p.x := by
  rw [gap, branch_k hb, ordinary_B hb]
  have hx := hp.x0
  have hr := hp.vb.r0
  unfold Site.B
  field_simp
  ring

lemma gap_pos (hp : p.Valid) (hb : p.b.t = 0) : 0 < gap p := by
  rw [gap_eq hp hb]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hp.va.t1) hp.va.r0)
    (sq_room hp.x0 hp.x1)) hp.x0

lemma same_gap (h : p.Same q) : gap p = gap q := by
  rw [gap, gap, h.ba, h.bb, h.k]

lemma pull_at (hp : p.Valid) (hb : p.b.t = 0) :
    pull (gap p) p.x = (1 - p.a.t) * p.a.r := by
  rw [pull, gap_eq hp hb, div_mul_cancel₀ _ hp.x0.ne', mul_div_cancel_right₀ _
    (sq_room hp.x0 hp.x1).ne']

lemma copy_at (hp : p.Valid) (hb : p.b.t = 0) :
    copy (p.a.B p.x) (gap p) p.x = p.a.t := by
  rw [copy, pull_at hp hb, Site.B]
  ring

lemma ordinary_at (hp : p.Valid) (hb : p.b.t = 0) :
    ordinary (p.b.B p.x) p.x = p.b.r := by
  rw [ordinary, ordinary_B hb, mul_div_cancel_left₀ _ hp.x0.ne']

lemma stay_eq (B g : ℝ) (x0 : 0 < x) (x1 : x < 1) :
    stay B g x = 1 - copy B g x - pull g x := by
  have hx := sq_room x0 x1
  have ht : 0 < 1 + x := by positivity
  unfold stay copy pull
  field_simp
  ring

lemma stay_at (hp : p.Valid) (hb : p.b.t = 0) :
    stay (p.a.B p.x) (gap p) p.x = p.a.ret := by
  rw [stay_eq _ _ hp.x0 hp.x1, copy_at hp hb, pull_at hp hb, Site.ret]
  ring

lemma copy_lt (B : ℝ) {g : ℝ} (hg : 0 < g)
    (x0 : 0 < x) (xy : x < y) (y1 : y < 1) : copy B g y < copy B g x := by
  unfold copy pull
  apply sub_lt_sub_left
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ (sq_room x0 (xy.trans y1)) (sq_room (x0.trans xy) y1)]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr xy) (by linarith : 0 < y + x)]
  linarith only [mul_lt_mul_of_pos_left hsq hg]

lemma stay_lt (B : ℝ) {g : ℝ} (hg : 0 < g) (x0 : 0 < x) (xy : x < y) :
    stay B g y < stay B g x := by
  unfold stay
  apply sub_lt_sub_left
  have y0 := x0.trans xy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left xy hg]

lemma ordinary_lt {H : ℝ} (hh : 0 < H) (x0 : 0 < x) (xy : x < y) :
    ordinary H y < ordinary H x :=
  (div_lt_div_iff₀ (x0.trans xy) x0).mpr (mul_lt_mul_of_pos_left xy hh)

/-- A fixed branch and reference rate leave no freedom in the physical vector. -/
lemma fixed (hp : p.Valid) (hq : q.Valid) (h : p.Same q)
    (hb : p.b.t = 0) (hb' : q.b.t = 0) (hx : p.x = q.x) : p.Physical q := by
  have ht : p.a.t = q.a.t := by
    rw [← copy_at hp hb, ← copy_at hq hb', h.ba, same_gap h, hx]
  have ha : p.a.r = q.a.r := by
    apply mul_left_cancel₀ (sub_pos.mpr hq.va.t1).ne'
    rw [← ht, ← pull_at hp hb, same_gap h, hx, pull_at hq hb', ht]
  have hr : p.b.r = q.b.r := by
    rw [← ordinary_at hp hb, ← ordinary_at hq hb', h.bb, hx]
  exact ⟨hx, ha, hr, ht, hb.trans hb'.symm⟩

end Three.Geo
