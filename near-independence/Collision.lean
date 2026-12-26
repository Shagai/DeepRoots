/- A finite witness for two sites with a shared early source.
   The five observed signs are R, F2, F3, Y2, Y3. True represents +1.
   This file uses only Lean core and proves the single interior example. -/

namespace Joint

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Choose the true branch with probability yes / total. -/
structure Coin where
  yes : Nat
  total : Nat

def Coin.mix (p : Coin) (whenTrue whenFalse : Nat) : Nat :=
  p.yes * whenTrue + (p.total - p.yes) * whenFalse

abbrev Coin.inside (p : Coin) : Prop := 0 < p.yes ∧ p.yes < p.total

abbrev Coin.differs (p q : Coin) : Prop := p.yes * q.total ≠ q.yes * p.total

structure Site where
  active : Coin
  copy : Coin
  early : Coin

/-- pp, pm, mp, mm are joint weights for keeping (+) or reversing (-)
    the two readings, in site order. -/
structure Errors where
  pp : Nat
  pm : Nat
  mp : Nat
  mm : Nat

def Errors.total (e : Errors) : Nat := e.pp + e.pm + e.mp + e.mm

abbrev Errors.independent (e : Errors) : Prop := e.pp * e.mm = e.pm * e.mp

/-- Restrict this witness to the open orthant with signs -, +, - for
    the two raw error means and their product mean, respectively. -/
abbrev Errors.inside (e : Errors) : Prop :=
  0 < e.pp ∧ 0 < e.pm ∧ 0 < e.mp ∧ 0 < e.mm ∧
  e.pp + e.pm < e.mp + e.mm ∧ e.pm + e.mm < e.pp + e.mp ∧
  e.pp + e.mm < e.pm + e.mp

/-- In this orthant these natural differences are strictly positive.
    Ratio of oriented product mean to product of oriented means. -/
def Errors.multiplier (e : Errors) : Coin :=
  ⟨(e.pm + e.mp - (e.pp + e.mm)) * e.total,
    (e.mp + e.mm - (e.pp + e.pm)) * (e.pp + e.mp - (e.pm + e.mm))⟩

structure Model where
  ref : Coin
  two : Site
  three : Site
  error : Errors

abbrev Site.inside (s : Site) : Prop :=
  s.active.inside ∧ s.copy.inside ∧ s.early.inside

abbrev Model.inside (p : Model) : Prop :=
  p.ref.inside ∧ p.two.inside ∧ p.three.inside ∧ p.error.inside

/-- At fixed early sign x and pre-copy value v, the copy targets the
    realized reference r. A late reading uses the post-copy final f. -/
def Site.finish (s : Site) (r f y x v : Bool) : Nat :=
  s.copy.mix (if f = r then 1 else 0) (if f = v then 1 else 0) *
  s.early.mix (if y = x then 1 else 0) (if y = f then 1 else 0)

/-- Sum over both signs of one fair baseline. The active branch uses h
    early and d before copying. Both times use the same switch. -/
def Site.weight (s : Site) (d h r f y : Bool) : Nat :=
  s.active.mix (2 * s.finish r f y h d)
    (s.finish r f y true true + s.finish r f y false false)

def Site.total (s : Site) : Nat :=
  2 * s.active.total * s.copy.total * s.early.total

/-- Conditional on d,h,r use independent site flags and a single JOINT
    error table. Each reversed reading needs the opposite input sign. -/
def Model.given (p : Model) (d h r f g y z : Bool) : Nat :=
  let a := p.two.weight d h r f y
  let b := p.two.weight d h r f (!y)
  let c := p.three.weight d h r g z
  let e := p.three.weight d h r g (!z)
  p.error.pp*a*c + p.error.pm*a*e + p.error.mp*b*c + p.error.mm*b*e

/-- Reference switches to d or uses a fair baseline. Sum over independent
    fair signs d (reference block) and h (shared outsider block). -/
def Model.cell (p : Model) (r f g y z : Bool) : Nat :=
  let atD := fun d =>
    p.ref.mix (if r = d then 2 else 0) 1 *
      (p.given d true r f g y z + p.given d false r f g y z)
  atD true + atD false

def Model.total (p : Model) : Nat :=
  4 * (2 * p.ref.total) * p.two.total * p.three.total * p.error.total

def both (f : Bool → Nat) : Nat := f false + f true

def Model.sumCells (p : Model) : Nat :=
  both fun r => both fun f => both fun g => both fun y => both fun z =>
    p.cell r f g y z

def first : Model :=
  ⟨⟨1, 7⟩, ⟨⟨6, 7⟩, ⟨1193, 1412⟩, ⟨49, 755⟩⟩,
    ⟨⟨7, 10⟩, ⟨49, 279⟩, ⟨291, 322⟩⟩, ⟨91, 49, 169, 91⟩⟩

def second : Model :=
  ⟨⟨1, 3⟩, ⟨⟨20, 21⟩, ⟨7913, 9884⟩, ⟨343, 2461⟩⟩,
    ⟨⟨1, 2⟩, ⟨17, 155⟩, ⟨485, 578⟩⟩,
    ⟨7*408538886101, 7*283372749699, 5615667990293, 3912155099107⟩⟩

abbrev Changed (p q : Model) : Prop :=
  p.ref.differs q.ref ∧ p.two.active.differs q.two.active ∧
  p.three.active.differs q.three.active ∧ p.two.copy.differs q.two.copy ∧
  p.three.copy.differs q.three.copy

abbrev Regular (p : Model) : Prop :=
  p.inside ∧ 0 < p.total ∧ 0 < p.error.multiplier.total ∧
  0 < p.error.multiplier.yes ∧ p.sumCells = p.total

def SamePositiveLaw (p q : Model) : Prop :=
  ∀ r f g y z : Bool,
    0 < p.cell r f g y z ∧ 0 < q.cell r f g y z ∧
    p.cell r f g y z * q.total = q.cell r f g y z * p.total

theorem regular : Regular first ∧ Regular second := by decide +kernel

theorem equalCells : SamePositiveLaw first second := by
  intro r f g y z
  cases r <;> cases f <;> cases g <;> cases y <;> cases z <;> decide +kernel

theorem exactMultipliers :
    first.error.multiplier.yes = first.error.multiplier.total ∧
    second.error.multiplier.yes * 295570 = second.error.multiplier.total * 290817 := by
  decide +kernel

/-- A single full-support probability law cannot specify the five
    physical rates or normalized dependence even in this strict subfamily. -/
theorem interiorCollision :
    ∃ p q : Model, Regular p ∧ Regular q ∧ SamePositiveLaw p q ∧
      p.error.independent ∧ ¬ q.error.independent ∧
      p.error.multiplier.differs q.error.multiplier ∧ Changed p q := by
  exact ⟨first, second, regular.1, regular.2, equalCells, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Joint
