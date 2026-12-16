import DeepRoots.Finite
import Mathlib.Data.Fin.VecNotation

/-!
# Three histories and a shared experiment

Lean indices 0, …, 4 denote positions 1, …, 5. The initial donor/source
precedes the observations. Conditional on that source, each site has its own
fair local state and its own independent switch. The time at which the switch
acts depends on membership in the source group.
-/

noncomputable section
namespace DeepRoots

abbrev Rate := {r : ℝ // 0 ≤ r ∧ r ≤ 1}
abbrev Site := Fin 5
abbrev Word := Site → Bool
abbrev Group := Site → Bool

structure Rates where
  copy : Site → Rate
  transfer : Rate

/-- The interior benchmark, with the final move from position 1 to position 5. -/
def benchmark : Rates where
  copy := ![⟨1/2, by norm_num⟩, ⟨2/3, by norm_num⟩, ⟨3/5, by norm_num⟩,
    ⟨3/4, by norm_num⟩, ⟨4/5, by norm_num⟩]
  transfer := ⟨1/4, by norm_num⟩

/-- H1 has one source lineage, H2 a source pair, H3 a common source for all five. -/
inductive Story where
  | H1
  | H2
  | H3
  deriving DecidableEq

def Story.group : Story → Group
  | .H1 => fun i => decide (i = 0)
  | .H2 => fun i => decide (i.val < 2)
  | .H3 => fun _ => true

/-- Independent randomness. A cell stores a local bit and a switch, in that order. -/
abbrev Cell := Bool × Bool
abbrev Cells := Site → Cell
abbrev Seed := (Bool × Bool) × Cells
abbrev Record := Word × Word

def coin (r : Rate) : Law Bool where
  mass b := if b then r.val else 1 - r.val
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr r.property.2
    · exact r.property.1
  total := by rw [Fintype.sum_bool]; simp

def fair : Law Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by rw [Fintype.sum_bool]; norm_num

def cellLaw (r : Rate) : Law Cell := fair.pair (coin r)

/-- First pair = hidden bit and final switch. All five cells are independent
of that pair and each other. The layout of a seed contains no history label. -/
def seeds (p : Rates) : Law Seed :=
  (fair.pair (coin p.transfer)).pair (Law.independent fun i => cellLaw (p.copy i))

/-- Vertically connected positions have already retained or replaced the source
at the earlier time. The others still have their own local baseline. -/
def early (member d : Bool) (x : Cell) : Bool :=
  if member then (if x.2 then d else x.1) else x.1

/-- In the intervening interval members are stable. Independently originating
recipients can copy the donor, overwriting the state actually present earlier. -/
def advance (member d switch old : Bool) : Bool :=
  if member then old else if switch then d else old

/-- Position five may finally copy position one. Only the old vector is read. -/
def finish (transfer : Bool) (x : Word) : Word :=
  fun i => if transfer && decide (i = 4) then x 0 else x i

def realize (g : Group) (s : Seed) : Record :=
  let before : Word := fun i => early (g i) s.1.1 (s.2 i)
  let later : Word := fun i => advance (g i) s.1.1 (s.2 i).2 (before i)
  (before, finish s.1.2 later)

def history (p : Rates) (g : Group) : Law Record := (seeds p).map (realize g)

/-- The observation channel discards the first of two actual snapshots. -/
def tips (p : Rates) (g : Group) : Law Word := (history p g).map Prod.snd

def experiment (p : Rates) (n : ℕ) (h : Story) : Law (Fin n → Word) :=
  (tips p h.group).iid n

/-- A common terminal value, derived below from the two different transitions. -/
def selected (d : Bool) (x : Cell) : Bool := if x.2 then d else x.1

theorem transition (member d : Bool) (x : Cell) :
    advance member d x.2 (early member d x) = selected d x := by
  cases member <;> rfl

/-- A coupling valid for every seed, including both states of the final switch. -/
theorem sameSeed (g : Group) (s : Seed) :
    (realize g s).2 = finish s.1.2 (fun i => selected s.1.1 (s.2 i)) := by
  simp only [realize, transition]

theorem tips_eq (p : Rates) (g k : Group) : tips p g = tips p k := by
  simp only [tips, history, Law.map_map, sameSeed]

theorem experiment_eq (p : Rates) (n : ℕ) (h k : Story) :
    experiment p n h = experiment p n k := by
  unfold experiment
  rw [tips_eq p h.group k.group]

/-- Identifiability means injectivity of the map from history to observable law. -/
theorem not_identifiable (p : Rates) (n : ℕ) :
    ¬ Function.Injective (experiment p n) := by
  intro inj
  have := inj (experiment_eq p n .H1 .H3)
  cases this

end DeepRoots
