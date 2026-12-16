import DeepRoots.Earlier
import DeepRoots.Table

/-!
# Dependence with fair marginals

Excluding a single uniform distribution would not by itself exclude every
independent distribution. Derive the one-coordinate marginals too.
-/

noncomputable section
namespace DeepRoots

theorem Law.expect_one {α : Type} [Fintype α] (p : Site → Law α)
    (i : Site) (f : α → ℝ) :
    (Law.independent p).expect (fun x => f (x i)) = (p i).expect f := by
  let j : Site := if i = 0 then 1 else 0
  have h : i ≠ j := by by_cases hi : i = 0 <;> simp [j, hi]
  simpa using Law.expect_two p i j h f (fun _ => 1)

theorem independent_marginal (p : Site → Law Bool) (i : Site) :
    (Law.independent p).map (fun y => y i) = p i := by
  ext b
  change (Law.independent p).expect (fun y => hit (y i) b) = _
  rw [Law.expect_one p i (fun a => hit a b)]
  simp [Law.expect, hit]

/-- For fixed transfer switch t, which earlier site supplies final position i? -/
def origin (t : Bool) (i : Site) : Site := if t && decide (i = 4) then 0 else i

theorem source_index (g : Group) (s : Seed) (i : Site) :
    (realize g s).2 i = selected s.1.1 (s.2 (origin s.1.2 i)) := by
  rw [sameSeed]
  unfold finish origin
  split <;> rfl

theorem mean_zero (p : Rates) (g : Group) (i : Site) :
    (tips p g).expect (fun y => sign (y i)) = 0 := by
  rw [tips, Law.expect_map, history, Law.expect_map]
  simp_rw [source_index]
  rw [seeds, Law.expect_pair]
  have e (z : Bool × Bool) :
      (Law.independent fun j => cellLaw (p.copy j)).expect
        (fun c => sign (selected z.1 (c (origin z.2 i)))) =
        sign z.1 * (p.copy (origin z.2 i)).val := by
    rw [Law.expect_one _ _ (fun a => sign (selected z.1 a)), sign_selected]
  simp_rw [e]
  rw [Law.expect_pair]
  simp [Law.expect, fair, coin, sign]
  ring

/-- No single terminal position is biased, for any of the permitted rates. -/
theorem fair_marginal (p : Rates) (g : Group) (i : Site) :
    (tips p g).map (fun y => y i) = fair := by
  ext b
  change (tips p g).expect (fun y => hit (y i) b) = 1/2
  rw [agreement_identity (tips p g) (fun y => y i) (fun _ => b)]
  simp_rw [mul_comm _ (sign b)]
  rw [Law.expect_scale, mean_zero]
  ring

/-- The benchmark law does not factor, even into differently biased coins. -/
theorem not_independent (g : Group) (q : Site → Law Bool) :
    tips benchmark g ≠ Law.independent q := by
  intro h
  have fairAt (i : Site) : q i = fair := by
    rw [← independent_marginal q i, ← h, fair_marginal]
  apply not_five_fair_coins g
  rw [h, funext fairAt]
  rfl

end DeepRoots
