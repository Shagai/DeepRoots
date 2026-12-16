import DeepRoots.Decision
import DeepRoots.Earlier
import DeepRoots.Table
import DeepRoots.Dependence
import DeepRoots.Reading

/-!
# A finite counterexample to historical identifiability

The following statement joins four checks. It quantifies over
every finite sample size and every randomized rule on the resulting
sample. No equivalence of the observation laws is supplied as a premise.
-/

namespace DeepRoots

/-- Distinct histories, indistinguishable observations, sharp decision ceiling. -/
theorem identifiability_limit :
    Function.Injective (fun h : Story => history benchmark h.group) ∧
    (∀ n : ℕ, ∀ h k : Story, experiment benchmark n h = experiment benchmark n k) ∧
    (∀ n : ℕ, ∀ r : Rule (Fin n → Word), r.mean (experiment benchmark n) ≤ 1/3) ∧
    (∀ n : ℕ, ∃ r : Rule (Fin n → Word), ∀ h,
      r.success (experiment benchmark n) h = 1/3) :=
  ⟨history_identifiable, experiment_eq benchmark, one_third benchmark, sharp benchmark⟩

end DeepRoots
