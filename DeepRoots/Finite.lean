import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probability on a finite set

All probabilities are real. In particular a randomized decision need not have
rational probabilities. Every law carries proofs of positivity (weak) and unit mass.
-/

noncomputable section
namespace DeepRoots

/-- A probability mass function on a finite alphabet. -/
@[ext]
structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

/-- The indicator of a specified value. -/
def hit {α : Type} [DecidableEq α] (x y : α) : ℝ := if x = y then 1 else 0

namespace Law

variable {α β γ I : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype I]

def expect (p : Law α) (f : α → ℝ) : ℝ := ∑ x, p.mass x * f x

@[simp] theorem expect_const (p : Law α) (r : ℝ) : p.expect (fun _ => r) = r := by
  rw [expect, ← Finset.sum_mul, p.total, one_mul]

theorem expect_mono (p : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem expect_add (p : Law α) (f g : α → ℝ) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_scale (p : Law α) (a : ℝ) (f : α → ℝ) :
    p.expect (fun x => a * f x) = a * p.expect f := by
  simp only [expect, Finset.mul_sum, mul_left_comm a]

/-- Push a law through an observation. Sum over the entire fibre of each output. -/
def map [DecidableEq β] (p : Law α) (f : α → β) : Law β where
  mass y := p.expect (fun x => hit (f x) y)
  nonneg y := Finset.sum_nonneg fun x _ =>
    mul_nonneg (p.nonneg x) (by dsimp only [hit]; split <;> norm_num)
  total := by
    simp only [expect]
    rw [Finset.sum_comm]
    simp [hit, p.total]

theorem expect_map [DecidableEq β] (p : Law α) (f : α → β) (g : β → ℝ) :
    (p.map f).expect g = p.expect (fun x => g (f x)) := by
  simp only [expect, map, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [hit]

theorem map_map [DecidableEq β] [DecidableEq γ] (p : Law α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (fun x => g (f x)) := by
  ext y
  exact expect_map p f (fun z => hit (g z) y)

/-- The two inputs are sampled independently. -/
def pair (p : Law α) (q : Law β) : Law (α × β) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, q.total, p.total]

theorem expect_pair (p : Law α) (q : Law β) (f : α × β → ℝ) :
    (p.pair q).expect f = p.expect (fun a => q.expect (fun b => f (a, b))) := by
  simp only [expect, pair, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

variable [DecidableEq I]

/-- Independent coordinates, with the law free to vary by coordinate. -/
def independent (p : I → Law α) : Law (I → α) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : I => α) (fun i a => (p i).mass a)]
    simp [Law.total]

def iid (p : Law α) (n : ℕ) : Law (Fin n → α) :=
  independent (fun _ => p)

theorem expect_product (p : I → Law α) (g : I → α → ℝ) :
    (independent p).expect (fun x => ∏ i, g i (x i)) =
      ∏ i, (p i).expect (g i) := by
  simp only [expect, independent, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I => α) (fun i a => (p i).mass a * g i a)).symm

/-- The expectation of a product on two distinct coordinates factors. -/
theorem expect_two (p : I → Law α) (i j : I) (h : i ≠ j) (f g : α → ℝ) :
    (independent p).expect (fun x => f (x i) * g (x j)) =
      (p i).expect f * (p j).expect g := by
  let k (u : I) (a : α) := (if i = u then f a else 1) * (if j = u then g a else 1)
  have hx (x : I → α) : ∏ u, k u (x u) = f (x i) * g (x j) := by
    simp only [k, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  have hk (u : I) : (p u).expect (k u) =
      (if i = u then (p u).expect f else 1) * (if j = u then (p u).expect g else 1) := by
    by_cases hi : i = u
    · subst u
      simp [k, Ne.symm h]
    by_cases hj : j = u
    · subst u
      simp [k, h]
    simp [k, hi, hj]
  simp_rw [← hx]
  rw [expect_product]
  simp only [hk, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

end Law
end DeepRoots
