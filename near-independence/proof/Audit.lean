import Near
import Lean.Util.CollectAxioms

/-!
Check the main results as statements about the individual probabilities.
Audit dependencies separately from the mathematical library.
-/

open Near

example (δ : ℝ) (h : 0 < δ) :
    ∃ m n : Model, m.Valid ∧ n.Valid ∧ m.x = 1/7 ∧ n.x = 1/3 ∧ n.x-m.x = 4/21 ∧
      m.error 1 1 * m.error (-1) (-1) = m.error 1 (-1) * m.error (-1) 1 ∧
      n.error 1 1 * n.error (-1) (-1) ≠ n.error 1 (-1) * n.error (-1) 1 ∧
      1 - δ < n.lam ∧ n.lam < 1 ∧
      1/20 < m.C ∧ (∀ r f g y z, 1/50000 < experiment m r f g y z) ∧
      (∀ r f g y z, experiment m r f g y z = experiment n r f g y z) := by
  obtain ⟨d, m, n, hd, hd', a, lm, ln⟩ := near_independence δ h
  have x := congrArg Prod.fst a.switches.1
  have y := congrArg Prod.fst a.switches.2
  change m.x = 1/7 at x
  change n.x = 1/3 at y
  exact ⟨m, n, a.firstValid, a.secondValid, x, y, by linarith,
    (Model.det_zero a.firstValid).mpr lm, fun eq => by
      linarith [(Model.det_zero a.secondValid).mp eq],
    by linarith, by linarith, a.contrast, a.positive, a.equal⟩

example (d : ℝ) (h : 0 < d) (h' : d ≤ 4753/295570) :
    (∃ m n, Agreement d m n ∧ m.lam = 1 ∧ n.lam = 1-d) ∧
    (∃ m n, Agreement d m n ∧ m.lam = 1+d ∧ n.lam = 1) :=
  ⟨below d h h', above d h h'⟩

example (m n : Model) (hm : m.Valid) (hn : n.Valid) (hl : m.lam = n.lam)
    (he : ∀ r f g y z, experiment m r f g y z = experiment n r f g y z) :
    m = n := calibrated hm hn hl he

#print axioms Near.Model.det_zero
#print axioms Near.Model.error_floor
#print axioms Near.Site.timing
#print axioms Near.Sampling.experiment_expanded
#print axioms Near.experiment_eq
#print axioms Near.experiment_sum
#print axioms Near.experiment_floor
#print axioms Near.Construction.exists_root
#print axioms Near.Construction.root_unique
#print axioms Near.Construction.prescribed
#print axioms Near.Construction.same
#print axioms Near.Construction.valid
#print axioms Near.Construction.gap
#print axioms Near.match_of_experiment_eq
#print axioms Near.calibrated
#print axioms Near.calibrated_independent
#print axioms Near.below
#print axioms Near.above
#print axioms Near.near_independence

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`Near,
    `Near.Model,
    `Near.Construction,
    `Near.Pair,
    `Near.Algebra,
    `Near.Channels,
    `Near.Validity,
    `Near.Physical,
    `Near.Root,
    `Near.Monotone,
    `Near.Prescribed,
    `Near.Sampling,
    `Near.Calibrated,
    `Near.Theorem]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen := #[]
  let mut checked := 0
  let mut scan : CollectAxioms.State := {}
  for name in env.header.moduleNames, m in env.header.moduleData do
    unless (`Near).isPrefixOf name do continue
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
