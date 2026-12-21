import Three.MotionChannels
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# A whole interval of alternative reference rates

The strict physical inequalities persist near the given rate. The copy
probability may start at zero, and either channel may be on a boundary.
Those weak constraints are handled separately by monotonicity on the
appropriate side. No feasibility of the remote endpoints is assumed.
-/

noncomputable section
namespace Three.Geo
open Filter Topology

variable {p : World} {B g x : ℝ}

def recipient (B g x : ℝ) : ℝ := pull g x / (1 - copy B g x)

lemma recipient_cancel (ht : copy B g x < 1) :
    (1 - copy B g x) * recipient B g x = pull g x :=
  mul_div_cancel₀ _ (sub_pos.mpr ht).ne'

lemma recipient_at (hp : p.Valid) (hb : p.b.t = 0) :
    recipient (p.a.B p.x) (gap p) p.x = p.a.r := by
  rw [recipient, copy_at hp hb, pull_at hp hb, mul_div_cancel_left₀ _
    (sub_pos.mpr hp.va.t1).ne']

lemma recipient_stay (x0 : 0 < x) (x1 : x < 1) (ht : copy B g x < 1) :
    (1 - copy B g x) * (1 - recipient B g x) = stay B g x := by
  rw [mul_sub, mul_one, recipient_cancel ht, stay_eq B g x0 x1]

lemma trial_product (B g H : ℝ) (x0 : 0 < x) (x1 : x < 1) :
    (pull g x + copy B g x * x) * ordinary H x = (g + B) * H := by
  have h : pull g x * (1 - x ^ 2) = g * x :=
    div_mul_cancel₀ _ (sq_room x0 x1).ne'
  have e : pull g x + copy B g x * x = (g + B) * x := by
    unfold copy
    linarith only [h]
  rw [e, ordinary, mul_assoc, mul_div_cancel₀ _ x0.ne']

structure Interior (p : World) (x : ℝ) : Prop where
  x0 : 0 < x
  x1 : x < 1
  t1 : copy (p.a.B p.x) (gap p) x < 1
  r0 : 0 < recipient (p.a.B p.x) (gap p) x
  r1 : recipient (p.a.B p.x) (gap p) x < 1
  z0 : 0 < ordinary (p.b.B p.x) x
  z1 : ordinary (p.b.B p.x) x < 1

/-- Even when the starting point has zero copying, the alternatives
on the open interval have a genuinely positive recipient. -/
def realized (p : World) (x : ℝ) : Prop :=
  ∃ q : World, q.Valid ∧ p.Same q ∧ q.x = x ∧ (0 < q.a.t ∨ 0 < q.b.t)

def interval (p : World) : Prop :=
  (∃ l < p.x, ∀ x, l < x → x < p.x → realized p x) ∨
  (∃ u > p.x, ∀ x, p.x < x → x < u → realized p x)

def roomA (p : World) (x : ℝ) : ℝ :=
  room p.a (copy (p.a.B p.x) (gap p) x) (stay (p.a.B p.x) (gap p) x)

def roomB (p : World) (x : ℝ) : ℝ := room p.b 0 (1 - ordinary (p.b.B p.x) x)

/-- Realize a proposed positive-copy point on the designated branch. -/
lemma realize (hp : p.Valid) (hb : p.b.t = 0) (hs : p.shared = false)
    (active : p.a.mem = true → 0 < p.a.t) (inside : Interior p x)
    (ht : 0 < copy (p.a.B p.x) (gap p) x)
    (fa : p.a.rho ≤ roomA p x) (fb : p.b.rho ≤ roomB p x) : realized p x := by
  obtain ⟨a, va, sa, ra, ta⟩ := tune hp.va inside.r0 inside.r1 ht.le inside.t1
    (fun m ↦ iff_of_false (active m).ne' ht.ne') (by
      rw [recipient_stay inside.x0 inside.x1 inside.t1]
      exact fa)
  obtain ⟨b, vb, sb, rb, tb⟩ := tune hp.vb inside.z0 inside.z1 (le_refl (0 : ℝ))
    zero_lt_one (fun _ ↦ iff_of_true hb rfl) (by simpa [roomB] using fb)
  let q : World := ⟨x, a, b, false⟩
  have hq : q.Valid := ⟨inside.x0, inside.x1, va, vb, Or.inr tb, by simp [q]⟩
  refine ⟨q, hq, ⟨?_, ?_, ?_, sa, sb, hs, ?_⟩, rfl, Or.inl (ht.trans_eq ta.symm)⟩
  · change p.a.B p.x = a.t + (1 - a.t) * x * a.r
    rw [ta, ra, mul_right_comm, recipient_cancel inside.t1, copy]
    ring
  · change p.b.B p.x = b.B x
    rw [ordinary_B tb, rb, ordinary, mul_div_cancel₀ _ inside.x0.ne']
  · have hh : 0 < p.b.B p.x := by rw [ordinary_B hb]; exact mul_pos hp.x0 hp.vb.r0
    rw [branch_k (p := q) tb]
    change p.k = ((1 - a.t) * a.r + a.t * x) * b.r
    rw [ta, ra, rb, recipient_cancel inside.t1, trial_product _ _ _ inside.x0 inside.x1,
      gap, sub_add_cancel, div_mul_cancel₀ _ hh.ne']
  · simp [hs]

lemma copy_cont (B g : ℝ) (x0 : 0 < x) (x1 : x < 1) : ContinuousAt (copy B g) x := by
  unfold copy pull
  fun_prop (disch := exact (sq_room x0 x1).ne')

lemma near_inside (hp : p.Valid) (hb : p.b.t = 0) : ∀ᶠ x in 𝓝 p.x, Interior p x := by
  have idc : ContinuousAt (fun y : ℝ ↦ y) p.x := continuousAt_id
  have ct := copy_cont (p.a.B p.x) (gap p) hp.x0 hp.x1
  have cr : ContinuousAt (recipient (p.a.B p.x) (gap p)) p.x := by
    have hn : 1 - copy (p.a.B p.x) (gap p) p.x ≠ 0 := by
      rw [copy_at hp hb]
      exact (sub_pos.mpr hp.va.t1).ne'
    unfold recipient pull
    fun_prop (disch := first | exact hn | exact (sq_room hp.x0 hp.x1).ne')
  have cz : ContinuousAt (ordinary (p.b.B p.x)) p.x :=
    continuousAt_const.div idc hp.x0.ne'
  filter_upwards [continuousAt_const.eventually_lt idc hp.x0,
    idc.eventually_lt continuousAt_const hp.x1,
    ct.eventually_lt continuousAt_const ((copy_at hp hb).trans_lt hp.va.t1),
    continuousAt_const.eventually_lt cr (hp.va.r0.trans_eq (recipient_at hp hb).symm),
    cr.eventually_lt continuousAt_const ((recipient_at hp hb).trans_lt hp.va.r1),
    continuousAt_const.eventually_lt cz (hp.vb.r0.trans_eq (ordinary_at hp hb).symm),
    cz.eventually_lt continuousAt_const ((ordinary_at hp hb).trans_lt hp.vb.r1)]
      with y hy hy' ht hr hr' hz hz'
  exact ⟨hy, hy', ht, hr, hr', hz, hz'⟩

lemma roomA_cont (hp : p.Valid) : ContinuousAt (roomA p) p.x := by
  have ct := copy_cont (p.a.B p.x) (gap p) hp.x0 hp.x1
  have cl : ContinuousAt (stay (p.a.B p.x) (gap p)) p.x := by
    have h := hp.x0
    unfold stay
    fun_prop (disch := positivity)
  unfold roomA
  cases m : p.a.mem with
  | true =>
    simp only [room, m, if_true]
    exact continuousAt_const.mul ct
  | false =>
    simp only [room, m, Bool.false_eq_true, if_false]
    exact continuousAt_const.mul cl

lemma roomB_cont (hp : p.Valid) : ContinuousAt (roomB p) p.x := by
  have idc : ContinuousAt (fun y : ℝ ↦ y) p.x := continuousAt_id
  have cz : ContinuousAt (ordinary (p.b.B p.x)) p.x :=
    continuousAt_const.div idc hp.x0.ne'
  unfold roomB
  cases m : p.b.mem with
  | true =>
    simp only [room, m, if_true]
    exact continuousAt_const
  | false =>
    simp only [room, m, Bool.false_eq_true, if_false]
    exact continuousAt_const.mul (continuousAt_const.sub cz)

/-- Moving down increases both copying and retention at the recipient.
At the ordinary site either membership or strict channel slack is needed. -/
lemma lower (hp : p.Valid) (hb : p.b.t = 0) (hs : p.shared = false)
    (active : p.a.mem = true → 0 < p.a.t)
    (free : p.b.mem = true ∨ p.b.c + p.b.d < 1) : interval p := by
  have hfit : ∀ᶠ y in 𝓝 p.x, p.b.rho ≤ roomB p y := by
    cases m : p.b.mem with
    | true =>
      exact Eventually.of_forall fun y ↦ by simp [roomB, room, member_rho m, m, hb]
    | false =>
      have slack := outsider_slack hp.vb m (free.resolve_left (by simp [m]))
      have h : p.b.rho < roomB p p.x := by
        simpa [roomB, ordinary_at hp hb, Site.ret, hb] using slack
      exact (continuousAt_const.eventually_lt (roomB_cont hp) h).mono fun _ hy ↦ hy.le
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((near_inside hp hb).and hfit)
  refine Or.inl ⟨l, hl, ?_⟩
  intro y ly yx
  obtain ⟨inside, fb⟩ := sub (show y ∈ Set.Ioo l u from ⟨ly, yx.trans hu⟩)
  have tc := copy_lt (p.a.B p.x) (gap_pos hp hb) inside.x0 yx hp.x1
  have sl := stay_lt (p.a.B p.x) (gap_pos hp hb) inside.x0 yx
  rw [copy_at hp hb] at tc
  rw [stay_at hp hb] at sl
  exact realize hp hb hs active inside (hp.va.t0.trans_lt tc) (enough hp.va tc.le sl.le) fb

/-- Moving up helps the ordinary site. Stay close enough to preserve positive
copying and the strict channel slack at the recipient. -/
lemma raise (hp : p.Valid) (hb : p.b.t = 0) (hs : p.shared = false)
    (pos : 0 < p.a.t) (slack : p.a.rho < room p.a p.a.t p.a.ret) : interval p := by
  have h : p.a.rho < roomA p p.x := by
    rw [roomA, copy_at hp hb, stay_at hp hb]
    exact slack
  have ht := continuousAt_const.eventually_lt (copy_cont (p.a.B p.x) (gap p) hp.x0 hp.x1)
    (pos.trans_eq (copy_at hp hb).symm)
  have hf := continuousAt_const.eventually_lt (roomA_cont hp) h
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((near_inside hp hb).and (ht.and hf))
  refine Or.inr ⟨u, hu, ?_⟩
  intro y xy yu
  obtain ⟨inside, tc, fa⟩ := sub (show y ∈ Set.Ioo l u from ⟨hl.trans xy, yu⟩)
  have hh : 0 < p.b.B p.x := by rw [ordinary_B hb]; exact mul_pos hp.x0 hp.vb.r0
  have hr := ordinary_lt hh hp.x0 xy
  rw [ordinary_at hp hb] at hr
  apply realize hp hb hs (fun _ ↦ pos) inside tc fa.le
  apply enough hp.vb hb.le
  simpa [Site.ret, hb] using (sub_lt_sub_left hr 1).le

lemma flip_interval (h : interval (flip p)) : interval p := by
  have back : ∀ {x}, realized (flip p) x → realized p x := by
    rintro x ⟨q, hq, hs, hx, positive⟩
    exact ⟨flip q, flip_valid hq, flip_same hs, hx, positive.symm⟩
  rcases h with ⟨l, hl, alt⟩ | ⟨u, hu, alt⟩
  · exact Or.inl ⟨l, hl, fun x hx hy ↦ back (alt x hx hy)⟩
  · exact Or.inr ⟨u, hu, fun x hx hy ↦ back (alt x hx hy)⟩

end Three.Geo
