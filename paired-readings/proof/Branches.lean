import Panels

/-!
Keep both outsider source signs until the last marginalization. Conditional
on the common block D, the reference R and the outsider sources, the site
switch, copy flag and private baseline at one site are independent of those
at the other site. A branch counts all switch and copy cases, integrating
the private fair baseline on the inactive paths.
-/
noncomputable section
namespace Paired.Panels

/-- Probability of (F=f,X=h) given the signs R=r, D=d and outsider P=o.
Activation takes X=P and pre-copy D. On inactivity, X and pre-copy share
the fair baseline. The realized R, not the block sign D, is copied. -/
def branch (i : Site) (r d o f h : Bool) : ℝ :=
  i.r * same h o * (i.t * same f r + (1 - i.t) * same f d)
  + (1-i.r) * (i.t * same f r / 2 + (1-i.t) * same f h / 2)

def retain (i : Site) (r d o f : Bool) : ℝ :=
  branch i r d o f true + branch i r d o f false

def unobserved (i : Site) (r d o : Bool) : ℝ :=
  retain i r d o true + retain i r d o false

/-- Fair source signs, either equal or independent. -/
def sources (together : Bool) (u v : Bool → ℝ) : ℝ :=
  if together then (u true * v true + u false * v false)/2
  else ((u true + u false)/2) * ((v true + v false)/2)

/-- Joint marginal of any two site events specified by conditional mass
functions indexed by the block D and each site's outsider P. -/
def integrate (together : Bool) (x : ℝ) (r : Bool) (u v : Bool → Bool → ℝ) : ℝ :=
  source x r true * sources together (u true) (v true)
  + source x r false * sources together (u false) (v false)

def ask (i : Site) (r f y z d o : Bool) : ℝ :=
  branch i r d o f true * reports i f true y z +
  branch i r d o f false * reports i f false y z

/-- Disjoint observed panels. No outcome ever requests reports from both sites. -/
def sample (m : Model) (shared : Bool) : Law :=
  (fun r f g => integrate shared m.x r
    (fun d o => retain m.a r d o f) (fun d o => retain m.b r d o g),
   fun r f y z => integrate shared m.x r (ask m.a r f y z) (unobserved m.b r),
   fun r f y z => integrate shared m.x r (unobserved m.a r) (ask m.b r f y z))

lemma branch_nonneg {i : Site} (h : i.Bounds) (r d o f w : Bool) :
    0 ≤ branch i r d o f w := by
  have a := h.r0
  have b := h.t0
  have c := sub_pos.mpr h.r1
  have l := sub_pos.mpr h.t1
  have u := same_nonneg w o
  have v := same_nonneg f r
  have t := same_nonneg f d
  have y := same_nonneg f w
  unfold branch
  positivity

theorem retain_eq (i : Site) (r d o f : Bool) : retain i r d o f = finalGiven i r d f := by
  simp only [retain, branch, finalGiven, same, sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem unobserved_eq (i : Site) (r d o : Bool) : unobserved i r d o = 1 := by
  simp only [unobserved, retain_eq, finalGiven, same, sign, Bool.false_eq_true, if_false, if_true]
  ring

lemma sources_one (s : Bool) (u : Bool → ℝ) :
    sources s u (fun _ => 1) = (u true + u false) / 2 := by
  cases s <;> simp [sources]

lemma sources_symm (s : Bool) (u v : Bool → ℝ) : sources s u v = sources s v u := by
  cases s <;> simp [sources] <;> ring

lemma integrate_symm (s : Bool) (x : ℝ) (r : Bool) (u v : Bool → Bool → ℝ) :
    integrate s x r u v = integrate s x r v u := by
  unfold integrate
  rw [sources_symm s (u true), sources_symm s (u false)]

theorem final_draw (m : Model) (s r f g : Bool) :
    integrate s m.x r (fun d o => retain m.a r d o f) (fun d o => retain m.b r d o g)
      = finals m r f g := by
  cases s <;> simp only [integrate, sources, retain_eq, finals, Bool.false_eq_true, if_false, if_true]
    <;> ring

def marginal (i : Site) (x : ℝ) (r f h : Bool) : ℝ :=
  source x r true * (branch i r true true f h + branch i r true false f h) / 2 +
  source x r false * (branch i r false true f h + branch i r false false f h) / 2

theorem marginal_eq (i : Site) (x : ℝ) (r f h : Bool) :
    marginal i x r f h = latent i x r f h := by
  simp only [marginal, branch, latent, source, same, sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem local_draw (i j : Site) (x : ℝ) (s r f y z : Bool) :
    integrate s x r (ask i r f y z) (unobserved j r) = site i x r f y z := by
  have h (d : Bool) : unobserved j r d = fun _ => 1 := funext (unobserved_eq j r d)
  simp only [integrate, h, sources_one, site]
  rw [← marginal_eq, ← marginal_eq]
  unfold marginal ask
  ring

theorem sample_eq (m : Model) (s : Bool) : sample m s = observe m := by
  apply Prod.ext
  · exact funext fun r => funext fun f => funext fun g => final_draw m s r f g
  apply Prod.ext
  · exact funext fun r => funext fun f => funext fun y => funext fun z =>
      local_draw m.a m.b m.x s r f y z
  · apply funext; intro r; apply funext; intro f; apply funext; intro y; apply funext; intro z
    change integrate s m.x r (unobserved m.a r) (ask m.b r f y z) = site m.b m.x r f y z
    rw [integrate_symm, local_draw]

theorem no_sharing_test (m : Model) : sample m true = sample m false := by
  rw [sample_eq, sample_eq]

theorem all_cells (m n : Model) (s t : Bool) :
    sample m s = sample n t ↔ m.measured = n.measured := by
  rw [sample_eq, sample_eq, same_law]

theorem rates {m n : Model} {s t : Bool} (hm : m.Bounds) (hn : n.Bounds)
    (a : m.a.Common n.a) (b : m.b.Common n.b) (h : sample m s = sample n t) :
    m.x = n.x ∧ m.a.r = n.a.r ∧ m.b.r = n.b.r ∧ m.a.t = n.a.t ∧ m.b.t = n.b.t :=
  Model.rates_unique hm hn a b ((all_cells m n s t).mp h)

end Paired.Panels
