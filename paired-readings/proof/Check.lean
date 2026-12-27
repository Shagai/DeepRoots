import Stability
import Lean.Util.CollectAxioms

open Paired Paired.Panels Paired.Extension

-- These examples pin both implications and the ordering of all quantifiers.
example (m n : Model) (s t : Bool) :
    sample m s = sample n t ↔ m.measured = n.measured := all_cells m n s t

example {m n : Model} (s t : Bool) (m0 : m.Bounds) (n0 : n.Bounds)
    (a : m.a.Common n.a) (b : m.b.Common n.b) (h : sample m s = sample n t) :
    m.x = n.x ∧ m.a.r = n.a.r ∧ m.b.r = n.b.r ∧ m.a.t = n.a.t ∧ m.b.t = n.b.t :=
  rates m0 n0 a b h

example {m n : Model} (hm : StrictModel m) (hn : StrictModel n)
    (same : finals m = finals n) (ε : ℝ) (pos : 0 < ε) :
    ∃ a b c d : Report, Match a c m.a.s n.a.s ε ∧ Match b d m.b.s n.b.s ε ∧
      ∀ s t : Bool, IsLaw (sample (install_pair m a b) s) ∧
        IsLaw (sample (install_pair n c d) t) ∧
        sample (install_pair m a b) s = sample (install_pair n c d) t :=
  universal hm hn same pos

example {m : Model} (s : Bool) (h : m.Bounds)
    (a : allowed m.a) (b : allowed m.b) :
    ∃ i j : Bool, entry (sample m s) i j = vector m :=
  menu h a b rfl

example (ε : ℝ) (pos : 0 < ε) :
    ∃ (p : Law) (a b c d : Report), Match a c (1/4) (1/3) ε ∧
      Match b d (1/4) (5/16) ε ∧ IsLaw p ∧
      ∀ i j : Bool, let m := specific a b c d i j;
        m.Bounds ∧ allowed m.a ∧ allowed m.b ∧ ∀ h : Bool, sample m h = p :=
  sharp pos

open Paired.Experiment Paired.Stability

example {ε : ℝ} (pos : 0 < ε) :
    ∃ (p : Law) (a b c d : Report),
      Match a c (1/4) (1/3) ε ∧ Match b d (1/4) (5/16) ε ∧ IsLaw p ∧ above p (1/96) ∧
      (∀ i j : Bool, let m := specific a b c d i j;
                       m.Bounds ∧ Channel m.a ∧ Channel m.b ∧ (∀ g, sample m g = p) ∧
                         entry p (!i) (!j) = vector m) ∧
      (∀ i j k l : Bool, (entry p i j).1 = (entry p k l).1 ↔ i = k ∧ j = l) :=
  saturated pos

example {i j : Site} {ε : ℝ}
    (hi : i.Bounds) (hj : j.Bounds) (same : i.summary = j.summary)
    (ht : i.p = i.u₁ * i.u₂) (hk : i.k ≠ 0) (he : 0 ≤ ε) (cap : relative j ε) :
    (1 - (min i.s j.s / max i.s j.s)^2) * largest i j ≤ 2 * ε :=
  timing_control hi hj same ht hk he (min_product cap)

example {m n : Model} {ε μ : ℝ} {i j : Bool}
    (hm : m.Bounds) (hn : n.Bounds) (eq : sample m i = sample n j)
    (he : 0 ≤ ε) (hu : 0 < μ)
    (ga : guard m.a n.a ε μ) (gb : guard m.b n.b ε μ) :
    let D := (1 - Real.sqrt (max 0 (1 - 2*ε/μ))) * ((1 - m.a.B m.x) * (1 - m.b.B m.x))
    |m.x - n.x| ≤ min 1 (2 * D / (m.C + D)) :=
  stability hm hn eq he hu ga gb

#print axioms Paired.Panels.same_bit
#print axioms Paired.Panels.time_sum
#print axioms Paired.Panels.error_sum
#print axioms Paired.Panels.report_sum
#print axioms Paired.Panels.expand_final
#print axioms Paired.Panels.expand_latent
#print axioms Paired.Panels.expand_site
#print axioms Paired.Panels.read_site
#print axioms Paired.Panels.read_observe
#print axioms Paired.Panels.factor
#print axioms Paired.Panels.same_law
#print axioms Paired.Panels.normalized
#print axioms Paired.Panels.positive
#print axioms Paired.Panels.retain_eq
#print axioms Paired.Panels.unobserved_eq
#print axioms Paired.Panels.marginal_eq
#print axioms Paired.Panels.sample_eq
#print axioms Paired.Panels.no_sharing_test
#print axioms Paired.Panels.all_cells
#print axioms Paired.Panels.rates
#print axioms Paired.Panels.time_install
#print axioms Paired.Panels.err_install
#print axioms Paired.Panels.installed_pmf
#print axioms Paired.Panels.fixed_finals
#print axioms Paired.Panels.universal
#print axioms Paired.Panels.menu
#print axioms Paired.Panels.distinct
#print axioms Paired.Panels.sharp

#print axioms Paired.Experiment.reference
#print axioms Paired.Experiment.physical
#print axioms Paired.Experiment.noise
#print axioms Paired.Experiment.readings
#print axioms Paired.Experiment.timing
#print axioms Paired.Experiment.error
#print axioms Paired.Experiment.promise
#print axioms Paired.Experiment.named_entry
#print axioms Paired.Experiment.local_floor
#print axioms Paired.Experiment.saturated
#print axioms Paired.Stability.timing_control
#print axioms Paired.Stability.local_bound
#print axioms Paired.Stability.min_product
#print axioms Paired.Stability.comparable
#print axioms Paired.Stability.diameter
#print axioms Paired.Stability.stability

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := [`Paired, `Extension, `Panels, `Branches, `Transfer, `Four, `Experiment, `Timing, `Diameter, `Stability]
  let mut state : CollectAxioms.State := {}
  let mut seen : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains name do continue
    let mut count := 0
    for decl in data.constants do
      if let .axiomInfo _ := decl then throwError "Project axiom {decl.name}"
      if decl.isUnsafe || decl.isPartial then throwError "Unsafe or partial {decl.name}"
      let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
      for ax in next.axioms do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {decl.name}"
      state := next
      count := count + 1
    if count == 0 then throwError "Empty project module {name}"
    seen := name :: seen
    logInfo m!"Audited {count} declarations in {name}."
  unless seen.length == modules.length do throwError "Missing project module"
  logInfo m!"Transitive axioms {state.axioms.qsort Name.lt}"
