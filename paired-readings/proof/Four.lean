import Transfer

/-!
A menu with four possible entries for the full rate vector. Some entries
can coincide or be physically inadmissible. Then a family attaining four
distinct reference rates under arbitrary positive relative tolerance.
-/
noncomputable section
namespace Paired.Panels
open Paired.Extension

def allowed (i : Site) : Prop :=
  (i.p = i.u₁ * i.u₂ ∧ i.k ≠ 0) ∨ i.k = i.q₁ * i.q₂

def select (z : Raw) (timing : Bool) : ℝ :=
  if timing then z.normalize.fromTiming else z.normalize.fromErrors

lemma two {i : Site} {x : ℝ} (h : i.Bounds) (hx : 0 < x) (ha : allowed i) :
    ∃ b : Bool, select (i.raw x) b = i.s := by
  rcases ha with ht|he
  · refine ⟨true, ?_⟩
    change (i.raw x).normalize.fromTiming = i.s
    rw [Site.normalize h hx, Site.timing_inverse h ht.1 ht.2]
  · refine ⟨false, ?_⟩
    change (i.raw x).normalize.fromErrors = i.s
    rw [Site.normalize h hx, Site.error_inverse h he]

abbrev Rates := ℝ × ℝ × ℝ × ℝ × ℝ
def vector (m : Model) : Rates := (m.x, m.a.r, m.b.r, m.a.t, m.b.t)

def entry (law : Law) (i j : Bool) : Rates :=
  let z := read law
  let a := select z.1 i
  let b := select z.2.1 j
  let u := 1 - z.1.B - a
  let v := 1 - z.2.1.B - b
  let c := z.2.2 - z.1.B * z.2.1.B
  let x := (c-u*v)/(c+u*v)
  let t := z.1.B - x*u/(1-x)
  let r := z.2.1.B - x*v/(1-x)
  (x, 1-a/(1-t), 1-b/(1-r), t, r)

/-- Every admissible answer occurs among four values determined by the law. -/
theorem menu {m : Model} {s : Bool} {p : Law} (h : m.Bounds) (a : allowed m.a)
    (b : allowed m.b) (hp : sample m s = p) :
    ∃ i j : Bool, entry p i j = vector m := by
  obtain ⟨i,u⟩ := two h.a h.x0 a
  obtain ⟨j,v⟩ := two h.b h.x0 b
  refine ⟨i,j,?_⟩
  rw [← hp, sample_eq]
  unfold entry
  rw [read_observe]
  dsimp only [Model.measured]
  rw [u,v]
  change (let x := ((m.a.B m.x * m.b.B m.x + m.C - m.a.B m.x * m.b.B m.x) - m.W) /
    ((m.a.B m.x * m.b.B m.x + m.C - m.a.B m.x * m.b.B m.x) + m.W)
          let t := m.a.B m.x - x * (1 - m.a.B m.x - m.a.s) / (1-x)
          let r := m.b.B m.x - x * (1 - m.b.B m.x - m.b.s) / (1-x)
          (x, 1-m.a.s/(1-t), 1-m.b.s/(1-r), t, r)) = vector m
  simp only [add_sub_cancel_left, ← Model.reference_inverse h,
    ← m.a.copy_inverse h.x1, ← m.b.copy_inverse h.x1,
    ← Site.switch_inverse h.a, ← Site.switch_inverse h.b]
  rfl

/-- The last six entries of the site are placeholders overwritten by the
construction. Only the physical probability pair (r,t) enters here. -/
def physical (r t : ℝ) : Site := ⟨r,t,0,0,0,0,0,0⟩

def design : Bool → Bool → Model
  | false, false => ⟨1/3, physical (3/5) (3/8), physical (3/5) (3/8)⟩
  | true, false => ⟨1/2, physical (1/2) (1/3), physical (2/3) (1/4)⟩
  | false, true => ⟨5/11, physical (11/17) (7/24), physical (11/21) (11/32)⟩
  | true, true => ⟨3/5, physical (5/9) (1/4), physical (3/5) (7/32)⟩

lemma design_valid (i j : Bool) : StrictModel (design i j) := by
  cases i <;> cases j <;> constructor
  all_goals first | apply StrictSite.mk <;> norm_num [design, physical]
                  | norm_num [design]

lemma design_data (i j : Bool) (m : Model) (h : m = design i j) :
    m.a.B m.x = 1/2 ∧ m.b.B m.x = 1/2 ∧ m.C = 1/8 ∧
    m.a.s = (if i then 1/3 else 1/4) ∧ m.b.s = (if j then 5/16 else 1/4) := by
  subst m
  cases i <;> cases j <;> norm_num [design, physical, Model.C, Site.B, Site.s]

def specific (a b c d : Report) (i j : Bool) : Model :=
  install_pair (design i j) (if i then c else a) (if j then d else b)

theorem distinct (a b c d : Report) (i j k l : Bool) :
    (specific a b c d i j).x = (specific a b c d k l).x ↔ i = k ∧ j = l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [specific, install_pair, design]

lemma allowed_report {ε : ℝ} {a b : Report} {s t : ℝ} (h : Match a b s t ε)
    (j : Bool) (i : Site) : allowed ((if j then b else a).install i) := by
  cases j
  · exact Or.inl ⟨a.timing_independent.mp h.times, h.left.k0.ne'⟩
  · exact Or.inr (b.error_independent.mp h.errors)

lemma choose_report {ε : ℝ} {a b : Report} {s t : ℝ} (h : Match a b s t ε)
    (j : Bool) : (if j then b else a).Admissible ε := by
  cases j
  · exact h.left
  · exact h.right

lemma choose_raw {ε : ℝ} {a b : Report} {s t : ℝ} (h : Match a b s t ε)
    (j : Bool) (B : ℝ) :
    (if j then b else a).raw (if j then t else s) B = a.raw s B := by
  cases j
  · rfl
  · exact (h.same_raw B).symm

lemma specific_moments {a b c d : Report} {ε : ℝ}
    (ha : Match a c (1/4) (1/3) ε) (hb : Match b d (1/4) (5/16) ε) (i j : Bool) :
    (specific a b c d i j).measured =
    (a.raw (1/4) (1/2), b.raw (1/4) (1/2), 3/8) := by
  let m := design i j
  obtain ⟨u,v,w,e,f⟩ := design_data i j m rfl
  change ((if i then c else a).install m.a |>.raw m.x,
    (if j then d else b).install m.b |>.raw m.x,
    m.a.B m.x * m.b.B m.x + m.C) = _
  rw [Report.installed_raw, Report.installed_raw, u, v, w, e, f, choose_raw ha i, choose_raw hb j]
  norm_num

/-- A common law under four independent choices of the named restriction.
The reports themselves meet the relative tolerance, by the two Match witnesses.
The separate 'distinct' theorem checks the four reference rates are distinct. -/
theorem sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Law) (a b c d : Report), Match a c (1/4) (1/3) ε ∧
      Match b d (1/4) (5/16) ε ∧ IsLaw p ∧
      ∀ i j : Bool, let m := specific a b c d i j;
                     m.Bounds ∧ allowed m.a ∧ allowed m.b ∧
                       ∀ h : Bool, sample m h = p := by
  obtain ⟨a,c,u⟩ := local_extension (s := 1/4) (s' := 1/3) (by norm_num) (by norm_num) hε
  obtain ⟨b,d,v⟩ := local_extension (s := 1/4) (s' := 5/16) (by norm_num) (by norm_num) hε
  have valid (i j : Bool) : (specific a b c d i j).Bounds := by
    have h := design_valid i j
    exact ⟨h.x0, h.x1, Report.installed_bounds (choose_report u i) h.a,
      Report.installed_bounds (choose_report v j) h.b⟩
  refine ⟨sample (specific a b c d false false) false, a, b, c, d, u, v,
    installed_pmf (valid false false) u.left v.left false, ?_⟩
  intro i j
  refine ⟨valid i j, allowed_report u i (design i j).a, allowed_report v j (design i j).b, ?_⟩
  intro h
  apply (all_cells _ _ _ _).mpr
  exact (specific_moments u v i j).trans (specific_moments u v false false).symm

end Paired.Panels
