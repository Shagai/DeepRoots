import Four

/-!
Expand the integrated branches by actual draws, interpret
the independence predicates on arbitrary binary tables, and challenge the
quantitative observed-cell bound and the four answer menu.
-/
noncomputable section
namespace Paired.Experiment
open Paired Paired.Extension Paired.Panels

def draw (p : ℝ) (g : Bool → ℝ) := p * g true + (1-p) * g false

def hit (a b : Bool) : ℝ := if a = b then 1 else 0

-- Draw block sign, switch and private baseline separately.
theorem reference (x : ℝ) (r d : Bool) :
    (draw (1/2) fun block => draw x fun active => draw (1/2) fun base =>
      hit d block * hit r (if active then block else base)) = source x r d := by
  cases r <;> cases d <;> norm_num [draw, hit, source, same_bit] <;> ring

-- One and the same inactive baseline is used twice. A copy uses r even if r differs from d.
theorem physical (i : Site) (r d o f h : Bool) :
    (draw i.r fun active => draw i.t fun copy => draw (1/2) fun base =>
      hit h (if active then o else base) *
      hit f (if copy then r else if active then d else base)) = branch i r d o f h := by
  cases f <;> cases h <;>
    simp only [draw, hit, branch, same_bit, Bool.false_eq_true, if_true, if_false,
      Bool.true_eq_false] <;> ring

abbrev Table2 := Bool → Bool → ℝ

def errors (i : Site) : Table2 := fun e f => err i (sign e) (sign f)

def draw2 (p g : Table2) : ℝ :=
  p false false * g false false + p false true * g false true +
  p true false * g true false + p true true * g true true

-- The boolean equality of two bits represents multiplication of their signs.
theorem noise (i : Site) (a b y z : Bool) :
    (draw2 (errors i) fun u v => hit y (u == a) * hit z (v == b)) =
      err i (sign y * sign a) (sign z * sign b) := by
  rw [multiply_sign, multiply_sign]
  cases a <;> cases b <;> cases y <;> cases z <;> simp [draw2, errors, hit]

theorem readings (i : Site) (f h y z : Bool) :
    (draw2 (time i) fun a b => draw2 (errors i) fun u v =>
      hit y (u == (if a then h else f)) * hit z (v == (if b then h else f))) =
    reports i f h y z := by
  simp_rw [noise]
  simp only [draw2, reports, Bool.false_eq_true, if_true, if_false]
  ring

def product (p : Table2) (a b : Bool) : ℝ :=
  (p a false + p a true) * (p false b + p true b)

def factors (p : Table2) : Prop := ∀ a b, p a b = product p a b

theorem timing (i : Site) : factors (time i) ↔ i.p = i.u₁ * i.u₂ := by
  constructor
  · intro h
    have e := h true true
    simp [product, time] at e
    exact e
  · intro h a b
    cases a <;> cases b <;> simp [product, time, h] <;> ring

theorem error (i : Site) : factors (errors i) ↔ i.k = i.q₁ * i.q₂ := by
  constructor
  · intro h
    have e := h true true
    simp [product, errors, err, sign] at e
    linarith only [e]
  · intro h a b
    cases a <;> cases b <;> simp [product, errors, err, sign, h] <;> ring

theorem gain_bounds {i : Site} (h : Channel i) : i.q₁ < 1 ∧ i.q₂ < 1 := by
  have x := h.errors false true
  have y := h.errors true false
  have z := h.errors false false
  simp [err, sign] at x y z
  constructor <;> linarith only [x,y,z]

-- The promises are now expressed in the row and column sums of the latent tables.
def named (i : Site) (b : Bool) : Prop :=
  if b then factors (time i) ∧ i.k ≠ 0 else factors (errors i)

theorem promise (i : Site) : allowed i ↔ named i true ∨ named i false := by
  simp [named, allowed, timing, error]

theorem select_named {i : Site} {b : Bool} {x : ℝ} (hi : i.Bounds) (hx : 0 < x)
    (h : named i b) : select (i.raw x) b = i.s := by
  cases b
  · exact (congrArg Summary.fromErrors (Site.normalize hi hx)).trans
      (Site.error_inverse hi ((error i).mp h))
  · exact (congrArg Summary.fromTiming (Site.normalize hi hx)).trans
      (Site.timing_inverse hi ((timing i).mp h.1) h.2)

-- Test the exact slot, including the order of the switch and copy coordinates.
theorem named_entry {m : Model} {i j : Bool} (hm : m.Bounds)
    (a : named m.a i) (b : named m.b j) (s : Bool) :
    entry (sample m s) i j = vector m := by
  rw [sample_eq, entry, read_observe]
  dsimp only [Model.measured]
  rw [select_named hm.a hm.x0 a, select_named hm.b hm.x0 b]
  simp only [Site.raw, add_sub_cancel_left]
  have eq := Model.reference_inverse hm
  unfold Model.W at eq
  rw [← eq, ← Site.copy_inverse m.a hm.x1,
    ← Site.copy_inverse m.b hm.x1, ← Site.switch_inverse hm.a, ← Site.switch_inverse hm.b]
  rfl

theorem report_floor {a : Report} {ε : ℝ} (ha : a.Admissible ε) (i : Site)
    (f h y z : Bool) : 1/12 < reports (a.install i) f h y z := by
  have hh (u v : Bool) :
      0 < err (a.install i) (sign y * sign u) (sign z * sign v) - 1/12 := by
    rw [multiply_sign, multiply_sign, err_install]
    exact sub_pos.mpr (ha.floor ..)
  have t := (channel_installed i ha).times
  have S := time_sum (a.install i)
  have ht := weighted_pos (t ..) (t ..) (t ..) (t ..) S (hh h h) (hh h f) (hh f h) (hh f f)
  unfold reports
  linarith only [ht, S]

-- Uniform in the chosen reading channel. This is one twelfth of the R,F mass.
theorem local_floor {a : Report} {ε x : ℝ} {i : Site} (ha : a.Admissible ε)
    (hi : StrictSite i) (hx : 0 < x) (hx' : x < 1) (r f y z : Bool) :
    (1 + i.B x * sign r * sign f) / 48 < site (a.install i) x r f y z := by
  have h := Report.installed_bounds ha hi
  have each (w : Bool) := mul_lt_mul_of_pos_left (report_floor ha i f w y z)
    (latent_pos h hx hx' r f w)
  have total : (latent (a.install i) x r f true + latent (a.install i) x r f false) / 12 =
      (1 + i.B x * sign r * sign f) / 48 := by
    rw [expand_latent, expand_latent]
    simp [sign, Site.B, Report.install]
    ring
  rw [← total, site]
  linarith only [each true, each false]

def above (p : Law) (c : ℝ) : Prop :=
  (∀ r f g, c < p.1 r f g) ∧ (∀ r f y z, c < p.2.1 r f y z) ∧
    (∀ r f y z, c < p.2.2 r f y z)

theorem witness_floor {a b : Report} {ε : ℝ} (ha : a.Admissible ε) (hb : b.Admissible ε)
    (s : Bool) : above (sample (install_pair (design false false) a b) s) (1/96) := by
  let m := design false false
  have h : StrictModel m := design_valid false false
  obtain ⟨A,B,C,_,_⟩ := design_data false false m rfl
  rw [sample_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro r f g
    change 1/96 < finals m r f g
    rw [expand_final, A, B, C]
    cases r <;> cases f <;> cases g <;> norm_num [even3, sign]
  · intro r f y z
    apply lt_of_le_of_lt _ (local_floor ha h.a h.x0 h.x1 r f y z)
    rw [A]
    cases r <;> cases f <;> norm_num [sign]
  · intro r f y z
    apply lt_of_le_of_lt _ (local_floor hb h.b h.x0 h.x1 r f y z)
    rw [B]
    cases r <;> cases f <;> norm_num [sign]

lemma label {a b : Report} {s t ε : ℝ} (h : Match a b s t ε) (j : Bool) (i : Site) :
    named ((if j then b else a).install i) (!j) := by
  cases j
  · exact ⟨(timing _).mpr (a.timing_independent.mp h.times), h.left.k0.ne'⟩
  · exact (error _).mpr (b.error_independent.mp h.errors)

-- The design flags and the inverse flags have opposite polarities. Check every slot.
theorem saturated {ε : ℝ} (pos : 0 < ε) :
    ∃ (p : Law) (a b c d : Report),
      Match a c (1/4) (1/3) ε ∧ Match b d (1/4) (5/16) ε ∧ IsLaw p ∧ above p (1/96) ∧
      (∀ i j : Bool, let m := specific a b c d i j;
                       m.Bounds ∧ Channel m.a ∧ Channel m.b ∧ (∀ g, sample m g = p) ∧
                         entry p (!i) (!j) = vector m) ∧
      (∀ i j k l : Bool, (entry p i j).1 = (entry p k l).1 ↔ i = k ∧ j = l) := by
  obtain ⟨p,a,b,c,d,u,v,h,all⟩ := sharp pos
  have law (i j g : Bool) : sample (specific a b c d i j) g = p := (all i j).2.2.2 g
  have slot (i j : Bool) : entry p (!i) (!j) = vector (specific a b c d i j) := by
    rw [← law i j false]
    exact named_entry (all i j).1 (label u i (design i j).a) (label v j (design i j).b) false
  refine ⟨p,a,b,c,d,u,v,h,?_,?_,?_⟩
  · rw [← law false false false]
    exact witness_floor u.left v.left false
  · intro i j
    exact ⟨(all i j).1, channel_installed (design i j).a (choose_report u i),
      channel_installed (design i j).b (choose_report v j), law i j, slot i j⟩
  · intro i j k l
    have left := slot (!i) (!j)
    have right := slot (!k) (!l)
    simp only [Bool.not_not] at left right
    rw [left, right]
    simp only [vector, distinct]
    cases i <;> cases j <;> cases k <;> cases l <;> decide

end Paired.Experiment
