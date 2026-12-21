import Three.Bounds
import Three.Motion

/-!
# Pointwise classification for the intermediate relation

This file concerns `World.Same`. Relating that predicate to equality of
the five-sign laws is a separate obligation. In particular, the shared
outsider case uses the physical equality already supplied in `Same.pinned`.
-/

noncomputable section
namespace Three
namespace Geo

variable {p : World}

lemma positive_failure (hp : p.Valid) (hs : p.shared = false)
    (pos : 0 < p.a.t) (hn : ¬ Criterion p) : interval p := by
  have hb := hp.one.resolve_left pos.ne'
  by_cases free : p.b.mem = true ∨ p.b.c + p.b.d < 1
  · exact lower hp hb hs (fun _ ↦ pos) free
  have mb : p.b.mem = false := by
    cases h : p.b.mem
    · rfl
    · exact (free (Or.inl h)).elim
  have unit : p.b.c + p.b.d = 1 :=
    hp.vb.cap.eq_of_not_lt (fun h ↦ free (Or.inr h))
  apply raise hp hb hs pos
  cases ma : p.a.mem with
  | true =>
    apply member_slack hp.va ma _ pos
    apply lt_of_le_of_ne hp.va.c0
    exact fun e ↦ hn (Or.inr (Or.inr (Or.inl ⟨ma, mb, pos, e.symm, unit⟩)))
  | false =>
    apply outsider_slack hp.va ma
    apply lt_of_le_of_ne hp.va.cap
    exact fun e ↦ hn (Or.inr (Or.inr (Or.inr (Or.inr ⟨ma, mb, e, unit⟩))))

/-- At a true zero we can designate either outsider as recipient. Choose
the branch that leaves the ordinary channel free to lose retention. -/
lemma zero_failure (hp : p.Valid) (hs : p.shared = false)
    (ha : p.a.t = 0) (hb : p.b.t = 0) (hn : ¬ Criterion p) : interval p := by
  cases ma : p.a.mem <;> cases mb : p.b.mem
  · rcases hp.vb.cap.lt_or_eq with slack | unit
    · exact lower hp hb hs (by simp [ma]) (Or.inr slack)
    · have slack := lt_of_le_of_ne hp.va.cap (fun e ↦
        hn (Or.inr (Or.inr (Or.inr (Or.inr ⟨ma, mb, e, unit⟩)))))
      exact flip_interval (lower (flip_valid hp) ha hs (by simp [flip, mb]) (Or.inr slack))
  · exact lower hp hb hs (by simp [ma]) (Or.inl mb)
  · exact flip_interval (lower (flip_valid hp) ha hs (by simp [flip, mb]) (Or.inl ma))
  · exact (hn (Or.inr (Or.inl ⟨ma, mb, ha, hb⟩))).elim

/-- Every failing point has one-sided alternatives with a positive recipient.
This includes a true zero of both copy probabilities. -/
lemma failure (hp : p.Valid) (hn : ¬ Criterion p) : interval p := by
  have hs : p.shared = false := by
    cases h : p.shared
    · rfl
    · exact (hn (Or.inl h)).elim
  rcases hp.va.t0.eq_or_lt with ha | ha
  · rcases hp.vb.t0.eq_or_lt with hb | hb
    · exact zero_failure hp hs ha.symm hb.symm hn
    · exact flip_interval (positive_failure (flip_valid hp) hs hb (fun h ↦ hn (flip_criterion h)))
  · exact positive_failure hp hs ha hn

end Geo

/-- A failure supplies every reference rate on a nonempty one-sided
open interval adjoining the true rate. -/
theorem rate_interval {p : World} (hp : p.Valid) (hn : ¬ Criterion p) :
    (∃ l < p.x, ∀ x, l < x → x < p.x → ∃ q : World, q.Valid ∧ p.Same q ∧ q.x = x) ∨
    (∃ u > p.x, ∀ x, p.x < x → x < u → ∃ q : World, q.Valid ∧ p.Same q ∧ q.x = x) := by
  have alt : ∀ {x}, Geo.realized p x → ∃ q : World, q.Valid ∧ p.Same q ∧ q.x = x := by
    rintro x ⟨q, hq, hs, hx, _⟩
    exact ⟨q, hq, hs, hx⟩
  rcases Geo.failure hp hn with ⟨l, hl, move⟩ | ⟨u, hu, move⟩
  · exact Or.inl ⟨l, hl, fun x hx hy ↦ alt (move x hx hy)⟩
  · exact Or.inr ⟨u, hu, fun x hx hy ↦ alt (move x hx hy)⟩

/-- Every admissible rival in the same intermediate class has the same
five physical rates exactly at the points described by the four rows. -/
theorem classify {p : World} (hp : p.Valid) :
    (∀ q : World, q.Valid → p.Same q → p.Physical q) ↔ Criterion p := by
  refine ⟨?_, fun hc _ hq h ↦ Geo.unique hp hc hq h⟩
  intro all
  by_contra hn
  rcases rate_interval hp hn with ⟨l, hl, move⟩ | ⟨u, hu, move⟩
  · obtain ⟨x, lx, xp⟩ := exists_between hl
    obtain ⟨q, hq, same, hx⟩ := move x lx xp
    exact xp.ne' ((all q hq same).x.trans hx)
  · obtain ⟨x, px, xu⟩ := exists_between hu
    obtain ⟨q, hq, same, hx⟩ := move x px xu
    exact px.ne ((all q hq same).x.trans hx)

end Three
