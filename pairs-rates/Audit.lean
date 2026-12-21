import Three
import Lean.Util.CollectAxioms

/-!
Separate contract and dependency checks. This file is never imported by
the mathematical library. The main contract below expands both the
conclusion and the admissible competitor quantification.
-/

open Three Three.Draw

example (p : World) (hp : p.Valid) :
    (∀ q : World, q.Valid →
      (∀ r f g y z, experiment p r f g y z = experiment q r f g y z) →
      p.x = q.x ∧ p.a.r = q.a.r ∧ p.b.r = q.b.r ∧ p.a.t = q.a.t ∧ p.b.t = q.b.t) ↔
    (p.shared = true ∨
      (p.a.mem = true ∧ p.b.mem = true ∧ p.a.t = 0 ∧ p.b.t = 0) ∨
      (p.a.mem = true ∧ p.b.mem = false ∧ 0 < p.a.t ∧ p.a.c = 0 ∧ p.b.c + p.b.d = 1) ∨
      (p.a.mem = false ∧ p.b.mem = true ∧ 0 < p.b.t ∧ p.b.c = 0 ∧ p.a.c + p.a.d = 1) ∨
      (p.a.mem = false ∧ p.b.mem = false ∧ p.a.c + p.a.d = 1 ∧ p.b.c + p.b.d = 1)) := by
  refine Iff.trans ?_ (identification hp)
  constructor
  · intro h q hq e
    obtain ⟨x, a, b, t, u⟩ := h q hq (by rw [e]; intros; rfl)
    exact ⟨x, a, b, t, u⟩
  · intro h q hq e
    have eq := h q hq (funext fun r ↦ funext fun f ↦ funext fun g ↦
      funext fun y ↦ funext fun z ↦ e r f g y z)
    exact ⟨eq.x, eq.ra, eq.rb, eq.ta, eq.tb⟩

example (p q : World) (hp : p.Valid) (hq : q.Valid)
    (h : ∀ r f g y z, width r + width f + width g + width y + width z ≤ 2 →
      marginal (experiment p) r f g y z = marginal (experiment q) r f g y z) :
    p.a.mem = q.a.mem ∧ p.b.mem = q.b.mem ∧ p.shared = q.shared ∧
      p.a.neg = q.a.neg ∧ p.b.neg = q.b.neg :=
  groups hp hq h

open Three.Example in
example :
    Left.Valid ∧ Right.Valid ∧ Criterion Left ∧ Criterion Right ∧ ¬ Left.Physical Right ∧
    (∀ r f g y z, width r + width f + width g + width y + width z ≤ 3 →
      marginal (experiment Left) r f g y z = marginal (experiment Right) r f g y z) ∧
    measure (experiment Left) signT signT unitT signT signT = 166 / 2816 ∧
    measure (experiment Right) signT signT unitT signT signT = 169 / 2816 ∧
    measure (experiment Right) signT signT unitT signT signT -
      measure (experiment Left) signT signT unitT signT signT = 3 / 2816 ∧
      experiment Left ≠ experiment Right :=
  fourth_needed

example (p : World) (hp : p.Valid) (hc : ¬ Criterion p) :
    (∃ l < p.x, ∀ x, l < x → x < p.x → ∃ q : World, q.Valid ∧
      experiment p = experiment q ∧ q.x = x ∧ (0 < q.a.t ∨ 0 < q.b.t)) ∨
    (∃ u > p.x, ∀ x, p.x < x → x < u → ∃ q : World, q.Valid ∧
      experiment p = experiment q ∧ q.x = x ∧ (0 < q.a.t ∨ 0 < q.b.t)) :=
  alternatives hp hc

#print axioms Three.Instrument.valid_use
#print axioms Three.Instrument.decode
#print axioms Three.Instrument.boundary
#print axioms Three.Site.valid_channel
#print axioms Three.Site.encode
#print axioms Three.Draw.experiment_eq
#print axioms Three.probability
#print axioms Three.two_iff_three
#print axioms Three.groups
#print axioms Three.two_more
#print axioms Three.nonshared
#print axioms Three.identification
#print axioms Three.alternatives
#print axioms Three.fourth_needed
#print axioms Three.Example.cell_counts
#print axioms Three.Example.one_draw

example (c : Three.Coordinate.Omit) :
    ∃ p q : World, p.Valid ∧ q.Valid ∧ p.shared = true ∧ q.shared = true ∧
    ThroughTwo (experiment p) (experiment q) ∧
    Coordinate.value (experiment p) c = Coordinate.value (experiment q) c ∧
    ¬ p.Physical q ∧ experiment p ≠ experiment q :=
  Coordinate.fixed c

open Three.Weak Three.Testing in
example (s t : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (n : ℕ) (α : ℝ) (hb : α < 1/2) :
    (risk (trials (prob (P s t)) n) (trials (prob (Q s t)) n) ≤ α →
      (1 - 2 * α) ^ 2 ≤ 13 / 2 * n * (3 / 2816 * s * t) ^ 2) ∧
    (1 ≤ 2 * α * (1 + n * (3 / 2816 * s * t) ^ 2 / 8) →
      risk (trials (prob (P s t)) n) (trials (prob (Q s t)) n) ≤ α) :=
  resources ⟨hs, hs', ht, ht'⟩ n hb

#print axioms Three.Testing.optimal
#print axioms Three.Testing.lower
#print axioms Three.Testing.upper
#print axioms Three.Testing.repeat_affinity
#print axioms Three.Testing.sandwich
#print axioms Three.Weak.endpoints
#print axioms Three.Weak.coincide
#print axioms Three.Weak.difference
#print axioms Three.Weak.separation
#print axioms Three.Weak.one_draw
#print axioms Three.Weak.resources
#print axioms Three.Weak.no_uniform_budget
#print axioms Three.Coordinate.fixed
#print axioms Three.contrast_suffices

example (p q : World) (hp : p.Valid) (hq : q.Valid) :
    experiment p = experiment q ↔ ThroughTwo (experiment p) (experiment q) ∧
      measure (experiment p) signT signT unitT signT signT -
        measure (experiment p) signT unitT signT signT signT =
      measure (experiment q) signT signT unitT signT signT -
        measure (experiment q) signT unitT signT signT signT :=
  contrast_suffices hp hq

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`Three,
    `Three.Model,
    `Three.Moments,
    `Three.Raw,
    `Three.Instrument,
    `Three.Primitive,
    `Three.Kernel,
    `Three.Expand,
    `Three.Law,
    `Three.Tensor,
    `Three.Marginal,
    `Three.Extract,
    `Three.Inverse,
    `Three.Example,
    `Three.Geometry,
    `Three.Bounds,
    `Three.MotionChannels,
    `Three.Motion,
    `Three.Classify,
    `Three.Identification,
    `Three.Cells,
    `Three.Testing,
    `Three.Attenuation,
    `Three.Floor,
    `Three.Distance,
    `Three.Detectability,
    `Three.Coordinate,
    `Three.Contrast]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen := #[]
  let mut checked := 0
  let mut scan : CollectAxioms.State := {}
  for name in env.header.moduleNames, m in env.header.moduleData do
    unless (`Three).isPrefixOf name do continue
    unless modules.contains name do throwError "Unexpected module {name}"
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
