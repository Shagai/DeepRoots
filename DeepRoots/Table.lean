import DeepRoots.Mass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A numerical certificate

Each integer below is a claim about one point probability, in position
order. The table is downstream of the probability model. It is never
consulted by the random experiment or the decision theorem.
-/

namespace DeepRoots

abbrev Pattern := Bool × Bool × Bool × Bool × Bool

def pack : Word ≃ Pattern where
  toFun y := (y 0, y 1, y 2, y 3, y 4)
  invFun a := ![a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def units : Pattern → ℕ
  | (true, false, false, false, false) => 7578
  | (true, false, false, false, true) => 3862
  | (true, false, false, true, false) => 1206
  | (true, false, false, true, true) => 2074
  | (true, false, true, false, false) => 1962
  | (true, false, true, false, true) => 1798
  | (true, false, true, true, false) => 774
  | (true, false, true, true, true) => 6346
  | (true, true, false, false, false) => 1602
  | (true, true, false, false, true) => 1838
  | (true, true, false, true, false) => 846
  | (true, true, false, true, true) => 7874
  | (true, true, true, false, false) => 738
  | (true, true, true, false, true) => 4622
  | (true, true, true, true, false) => 2574
  | (true, true, true, true, true) => 31106
  | (false, false, false, false, false) => 31106
  | (false, false, false, false, true) => 2574
  | (false, false, false, true, false) => 4622
  | (false, false, false, true, true) => 738
  | (false, false, true, false, false) => 7874
  | (false, false, true, false, true) => 846
  | (false, false, true, true, false) => 1838
  | (false, false, true, true, true) => 1602
  | (false, true, false, false, false) => 6346
  | (false, true, false, false, true) => 774
  | (false, true, false, true, false) => 1798
  | (false, true, false, true, true) => 1962
  | (false, true, true, false, false) => 2074
  | (false, true, true, false, true) => 1206
  | (false, true, true, true, false) => 3862
  | (false, true, true, true, true) => 7578

theorem alphabet_size : Fintype.card Word = 32 := by simp [Word, Site]

theorem conditional_five (p : Rates) (d t : Bool) (y : Word) :
    conditional p d t y = (if t then hit (y 0) (y 4) else 1) *
      (emission (p.copy 0) d (y 0) * emission (p.copy 1) d (y 1) *
        emission (p.copy 2) d (y 2) * emission (p.copy 3) d (y 3) *
        (if t then 1 else emission (p.copy 4) d (y 4))) := by
  simp [conditional, Fin.prod_univ_five,
    show (2 : Site) ≠ 4 by decide, show (3 : Site) ≠ 4 by decide]

set_option maxHeartbeats 3000000 in
theorem formula_units (y : Word) :
    formula benchmark y = (units (pack y) : ℝ) / 153600 := by
  have r₀ : (benchmark.copy 0).val = 1/2 := rfl
  have r₁ : (benchmark.copy 1).val = 2/3 := rfl
  have r₂ : (benchmark.copy 2).val = 3/5 := rfl
  have r₃ : (benchmark.copy 3).val = 3/4 := rfl
  have r₄ : (benchmark.copy 4).val = 4/5 := rfl
  have t : benchmark.transfer.val = 1/4 := rfl
  change formula benchmark y = (units (y 0, y 1, y 2, y 3, y 4) : ℝ) / 153600
  simp only [formula, conditional_five, emission, r₀, r₁, r₂, r₃, r₄, t, hit]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> cases y 4 <;>
    norm_num [units]

/-- Every one of the 32 probabilities, for each choice of the source group. -/
theorem exact_mass (g : Group) (y : Word) :
    (tips benchmark g).mass y = (units (pack y) : ℝ) / 153600 :=
  (mass_formula benchmark g y).trans (formula_units y)

theorem positive_mass (g : Group) (y : Word) : 0 < (tips benchmark g).mass y := by
  rw [exact_mass]
  obtain ⟨a, b, c, d, e⟩ := pack y
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> norm_num [units]

theorem mass_total (g : Group) : ∑ y, (tips benchmark g).mass y = 1 :=
  (tips benchmark g).total

/-- Distance to five independent fair bits. The comparator is deliberately narrow. -/
theorem total_variation (g : Group) :
    (∑ y, |(tips benchmark g).mass y - 1/32|) / 2 = 4213/9600 := by
  simp_rw [exact_mass]
  rw [Equiv.sum_comp pack (fun x => |(units x : ℝ) / 153600 - 1/32|)]
  norm_num [Fintype.sum_prod_type, units]

theorem fair_mass (y : Word) : (fair.iid 5).mass y = 1/32 := by
  change (∏ _ : Fin 5, (1/2 : ℝ)) = _
  norm_num

theorem not_five_fair_coins (g : Group) : tips benchmark g ≠ fair.iid 5 := by
  intro h
  have tv := total_variation g
  rw [h] at tv
  simp_rw [fair_mass] at tv
  norm_num at tv

end DeepRoots
