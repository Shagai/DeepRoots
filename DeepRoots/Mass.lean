import DeepRoots.Histories

/-!
# Closed expression for each observed probability

The calculation below marginalizes independent random choices in the
two-snapshot construction. The final overwrite releases the constraint on
the old fifth bit. It may only produce words with equal first and last bits.
-/

noncomputable section
namespace DeepRoots

def emission (r : Rate) (d b : Bool) : ℝ :=
  if d = b then (1 + r.val) / 2 else (1 - r.val) / 2

theorem selected_hit (r : Rate) (d b : Bool) :
    (cellLaw r).expect (fun x => hit (selected d x) b) = emission r d b := by
  rw [cellLaw, Law.expect_pair]
  cases d <;> cases b <;> simp [Law.expect, fair, coin, selected, hit, emission] <;> ring

/-- Pointwise identity for the two possible fibres of the last operation. -/
theorem finish_hit (t : Bool) (x y : Word) :
    hit (finish t x) y =
      (if t then hit (y 0) (y 4) else 1) *
        ∏ i, if t = true ∧ i = 4 then 1 else hit (x i) (y i) := by
  by_cases h : finish t x = y
  · subst y
    have first : (if t then hit (finish t x 0) (finish t x 4) else 1) = 1 := by
      cases t <;> simp [finish, hit]
    have each (i : Site) : (if t = true ∧ i = 4 then 1
        else hit (x i) (finish t x i)) = 1 := by
      by_cases ht : t = true ∧ i = 4 <;> simp [finish, hit, ht]
    rw [first]
    simp_rw [each]
    simp [hit]
  · rw [hit, if_neg h]
    by_cases conflict : t = true ∧ y 0 ≠ y 4
    · simp [hit, conflict.1, conflict.2]
    have missing : ∃ i, ¬(t = true ∧ i = 4) ∧ x i ≠ y i := by
      by_contra! all
      apply h
      funext i
      by_cases ht : t = true ∧ i = 4
      · have same : y 0 = y 4 := by_contra fun ne => conflict ⟨ht.1, ne⟩
        have ref : x 0 = y 0 := all 0 (by simp)
        simp [finish, ht.1, ht.2, ref, same]
      · simp [finish, ht, all i (fun ht1 ht2 => ht ⟨ht1, ht2⟩)]
    obtain ⟨i, active, ne⟩ := missing
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [active, hit, ne]), mul_zero]

def conditional (p : Rates) (d t : Bool) (y : Word) : ℝ :=
  (if t then hit (y 0) (y 4) else 1) *
    ∏ i, if t = true ∧ i = 4 then 1 else emission (p.copy i) d (y i)

theorem marginalize (p : Rates) (d t : Bool) (y : Word) :
    (Law.independent fun i => cellLaw (p.copy i)).expect
      (fun c => hit (finish t (fun i => selected d (c i))) y) = conditional p d t y := by
  let f (i : Site) (c : Cell) :=
    if t = true ∧ i = 4 then 1 else hit (selected d c) (y i)
  have hf (i : Site) :
      (cellLaw (p.copy i)).expect (f i) =
        if t = true ∧ i = 4 then 1 else emission (p.copy i) d (y i) := by
    by_cases h : t = true ∧ i = 4 <;> simp [f, h, selected_hit]
  simp_rw [finish_hit]
  rw [Law.expect_scale, Law.expect_product _ f]
  simp_rw [hf]
  rfl

def formula (p : Rates) (y : Word) : ℝ :=
  (1/2) * (p.transfer.val * conditional p true true y +
    (1 - p.transfer.val) * conditional p true false y) +
  (1/2) * (p.transfer.val * conditional p false true y +
    (1 - p.transfer.val) * conditional p false false y)

theorem mass_formula (p : Rates) (g : Group) (y : Word) :
    (tips p g).mass y = formula p y := by
  rw [tips, history, Law.map_map]
  change (seeds p).expect (fun s => hit (realize g s).2 y) = _
  simp_rw [sameSeed]
  rw [seeds, Law.expect_pair]
  simp_rw [marginalize]
  rw [Law.expect_pair]
  simp [formula, Law.expect, fair, coin]

end DeepRoots
