import DeepRoots
import Lean.Util.CollectAxioms

/-!
# Independent type contracts and transitive axiom audit

This file is checked separately and is never imported by the library.
Use an explicit module list so an audit of an empty or partial import fails.
-/

open DeepRoots DeepRoots.Story

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Pin the scientific meanings independently of the proofs using these names.
example : H1.group = (fun i => decide (i = 0)) := rfl
example : H2.group = (fun i => decide (i.val < 2)) := rfl
example : H3.group = (fun _ => true) := rfl
example : triple = (fun i => decide (i.val < 3)) := rfl

example (p : Rates) (s : Seed) :
    (seeds p).mass s = (1/2 * (if s.1.2 then p.transfer.val else 1 - p.transfer.val)) *
      ∏ i, (1/2 * (if (s.2 i).2 then (p.copy i).val else 1 - (p.copy i).val)) := rfl

example (member d b c : Bool) :
    early member d (b, c) = (if member && c then d else b) := by
  cases member <;> cases c <;> rfl

example (member d c old : Bool) :
    advance member d c old = (if !member && c then d else old) := by
  cases member <;> cases c <;> rfl

example (t : Bool) (y : Word) (i : Site) :
    finish t y i = (if t && decide (i = 4) then y 0 else y i) := rfl

example (g : Group) (s : Seed) :
    let before : Word := fun i => early (g i) s.1.1 (s.2 i)
    let later : Word := fun i => advance (g i) s.1.1 (s.2 i).2 (before i)
    realize g s = (before, finish s.1.2 later) := rfl

example (p : Rates) (n : ℕ) (h : Story) (x : Fin n → Word) :
    (experiment p n h).mass x =
      ∏ j, (seeds p).expect (fun s => hit (realize h.group s).2 (x j)) := by
  simp only [experiment, tips, history, Law.map_map]
  rfl

example (n : ℕ) (p : Rates) (r : Rule (Fin n → Word)) (h : Story) :
    r.success (experiment p n) h =
      ∑ x, (experiment p n h).mass x * r.call x h := rfl

example (z : Record) : keepEarlier z = (z.2, z.1 1, z.1 2) := rfl

example (date flip old now : Bool) :
    readBit (date, flip) old now =
      (if flip then !(if date then old else now) else (if date then old else now)) := rfl

example (u e : Rate) : instrument u e = (coin u).pair (coin e) := rfl

example (u e : Rate) (a b : ℝ) :
    adjusted u e a b = e.val + (1 - 2 * e.val) * (u.val * a + (1 - u.val) * b) := rfl

example (u e : Rate) (h : Story) :
    let q := (coin u).pair (coin e)
    readings u e h = ((enriched benchmark h.group).pair (q.pair q)).map (fun z =>
      (z.1.1, readBit z.2.1 z.1.2.1 (z.1.1 1), readBit z.2.2 z.1.2.2 (z.1.1 2))) := rfl

-- Pin the conclusions separately from the implementation.

example :
    Function.Injective (fun h : Story => history benchmark h.group) ∧
    (∀ n : ℕ, ∀ h k : Story, experiment benchmark n h = experiment benchmark n k) ∧
    (∀ n : ℕ, ∀ r : Rule (Fin n → Word), r.mean (experiment benchmark n) ≤ 1/3) ∧
    (∀ n : ℕ, ∃ r : Rule (Fin n → Word), ∀ h,
      r.success (experiment benchmark n) h = 1/3) := identifiability_limit

example (p : Rates) (n : ℕ) : ¬Function.Injective (experiment p n) :=
  not_identifiable p n

example (p : Rates) (n : ℕ) (r : Rule (Fin n → Word)) :
    ¬∀ h, 4/5 ≤ r.success (experiment p n) h := no_eighty p n r

example (g : Group) (y : Word) : (tips benchmark g).mass y =
    (units (y 0, y 1, y 2, y 3, y 4) : ℝ) / 153600 := exact_mass g y

example (p : Rates) (g : Group) (i : Site) :
    (tips p g).map (fun y => y i) = fair := fair_marginal p g i

example (g : Group) (q : Site → Law Bool) :
    tips benchmark g ≠ Law.independent q := not_independent g q

example (p : Rates) : triple ≠ Story.H3.group ∧ enriched p triple = enriched p Story.H3.group :=
  partial_still_mimics p

example (u e : Rate) :
    Function.Injective (readings u e) ↔ u.val ≠ 0 ∧ e.val ≠ 1/2 := reading_criterion u e

example (p : Rates) (n : ℕ) (r : Rule (Fin n → Word)) :
    r.mean (experiment p n) = ((experiment p n H1).expect r.called) / 3 :=
  mean_eq_coverage_div_three p n r

example (p : Rates) (n : ℕ) (r : Rule (Fin n → Word)) :
    ∃ h, r.success (experiment p n) h ≤ 1/3 := worst_case p n r

example (p : Rates) (n : ℕ) (r : Rule (Fin n → Word))
    (w : Story → ℝ) (hw : ∀ h, 0 ≤ w h) :
    w H1 * r.success (experiment p n) H1 + w H2 * r.success (experiment p n) H2 +
      w H3 * r.success (experiment p n) H3 ≤ max (max (w H1) (w H2)) (w H3) :=
  prior_ceiling p n r w hw

example (p : Rates) (n : ℕ) (w : Story → ℝ) :
    ∃ r : Rule (Fin n → Word),
      w H1 * r.success (experiment p n) H1 + w H2 * r.success (experiment p n) H2 +
        w H3 * r.success (experiment p n) H3 = max (max (w H1) (w H2)) (w H3) :=
  prior_sharp p n w

example (g : Group) :
    (∑ y, |(tips benchmark g).mass y - 1/32|) / 2 = 4213/9600 := total_variation g

example : earlyAgreement benchmark triple 3 = 1/2 ∧
    earlyAgreement benchmark H3.group 3 = 11/16 ∧
    history benchmark triple ≠ history benchmark H3.group := fourth_separates

example (u e : Rate) : Function.Injective (fun h => signature (readings u e h)) ↔
    u.val ≠ 0 ∧ e.val ≠ 1/2 := signature_criterion u e

example (u e : Rate) (lost : u.val = 0 ∨ e.val = 1/2) (a b : Story) :
    readings u e a = readings u e b := readings_collapse u e lost a b

example :
    let a := readings ⟨1/2, by norm_num⟩ ⟨0, by norm_num⟩ H1
    let b := readings ⟨1, by norm_num⟩ ⟨1/4, by norm_num⟩ H3
    signature a = (7/12, 23/40) ∧ signature b = signature a ∧
    sameSite a = 5/6 ∧ sameSite b = 3/4 ∧ a ≠ b := unequal_quality

#print axioms DeepRoots.identifiability_limit
#print axioms DeepRoots.exact_mass
#print axioms DeepRoots.not_independent
#print axioms DeepRoots.reading_criterion
#print axioms DeepRoots.partial_still_mimics

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`DeepRoots, `DeepRoots.Finite, `DeepRoots.Histories,
    `DeepRoots.Decision, `DeepRoots.Earlier, `DeepRoots.Reading, `DeepRoots.Mass,
    `DeepRoots.Table, `DeepRoots.Dependence]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen := #[]
  let mut checked := 0
  -- Share the visited set across roots. This runs the same traversal as #print axioms.
  let mut scan : CollectAxioms.State := {}
  for name in env.header.moduleNames, m in env.header.moduleData do
    unless (`DeepRoots).isPrefixOf name do continue
    unless modules.contains name do throwError "Unexpected project module {name}"
    seen := seen.push name
    for decl in m.constants do
      if let .axiomInfo _ := decl then throwError "Project axiom {decl.name}"
      if decl.isUnsafe || decl.isPartial then throwError "Unsafe or partial {decl.name}"
      let (_, next) := ((CollectAxioms.collect decl.name).run env).run scan
      for ax in next.axioms do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {decl.name}"
      scan := next
      checked := checked + 1
  for name in modules do
    unless seen.contains name do throwError "Missing module {name}"
  if checked == 0 then throwError "No declarations"
  logInfo m!"Audit passed for {checked} declarations across {seen.size} modules."
  logInfo m!"Transitive axioms {scan.axioms.qsort Name.lt}"
