import Three.Identification

/-! No single fourth-order coordinate product, fixed in advance,
suffices on top of all pair marginals. The counterexample can depend
on the chosen product. Nothing here rules out an adaptive design or
a transformed statistic. -/

noncomputable section
namespace Three.Coordinate
open Draw

inductive Omit where
  | ref | siteA | siteB | readingA | readingB

def value (m : Law) : Omit → ℝ
  | .ref => measure m unitT signT signT signT signT
  | .siteA => measure m signT unitT signT signT signT
  | .siteB => measure m signT signT unitT signT signT
  | .readingA => measure m signT signT signT unitT signT
  | .readingB => measure m signT signT signT signT unitT

def product (p : World) : Omit → ℝ
  | .ref => p.abYY
  | .siteA => p.RbYY
  | .siteB => p.RaYY
  | .readingA => p.b.C p.k (p.a.B p.x)
  | .readingB => p.a.C p.k (p.b.B p.x)

lemma read {p : World} (hp : p.Valid) (c : Omit) :
    value (experiment p) c = product p c := by
  rw [experiment_eq hp]
  cases c <;> simp only [value, product, integral hp] <;> norm_num [unitT, signT, tensor]

def Witness (c : Omit) : Prop :=
  ∃ p q : World, p.Valid ∧ q.Valid ∧ p.shared = true ∧ q.shared = true ∧
    ThroughTwo (experiment p) (experiment q) ∧ value (experiment p) c = value (experiment q) c ∧
    ¬ p.Physical q ∧ experiment p ≠ experiment q

def flip (p : World) : World := ⟨p.x, p.b, p.a, p.shared⟩

def row (x ri rj t di dj : ℝ) : World :=
  ⟨x, ⟨ri, t, 1/4, di, false, false⟩, ⟨rj, 0, 1/4, dj, false, false⟩, true⟩

def A : World := row (1/3) (3/5) (1/2) (3/8) (1/3) (1/3)
def B : World := row (1/2) (4/5) (1/3) (1/6) (1/2) (1/4)
def S : World := row (1/2) (1/4) (1/2) (1/7) (7/18) (1/2)

private lemma witness {p q : World} {c : Omit} (hp : p.Valid) (hq : q.Valid)
    (hs : p.shared = true) (ht : q.shared = true) (h : PairEq p q)
    (e : product p c = product q c) (hne : ¬ p.Physical q) : Witness c := by
  refine ⟨p, q, hp, hq, hs, ht, ?_, ?_, hne, ?_⟩
  · rw [experiment_eq hp, experiment_eq hq, two_iff_pairs hp hq]
    exact h
  · rw [read hp, read hq, e]
  · exact fun he ↦ hne (((identification hp).mpr (Or.inl hs)) q hq he)

private lemma valid : A.Valid ∧ B.Valid ∧ S.Valid := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [A, B, S, row]

private lemma agrees : PairEq A B ∧ PairEq (flip A) (flip B) ∧ PairEq S (flip S) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;>
    norm_num [World.YY, World.M, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, flip, row, A, B, S]

theorem fixed : ∀ c : Omit, Witness c := by
  obtain ⟨a, b, s⟩ := valid
  obtain ⟨ab, ba, ss⟩ := agrees
  have neq : ¬ A.Physical B := by intro e; have h := e.x; norm_num [A, B, row] at h
  have neq' : ¬ (flip A).Physical (flip B) :=
    fun e ↦ neq ⟨e.x, e.rb, e.ra, e.tb, e.ta⟩
  have ns : ¬ S.Physical (flip S) := by
    intro e
    have h := e.ta
    norm_num [flip, S, row] at h
  intro c
  cases c
  · refine witness s (Geo.flip_valid s) rfl rfl ss ?_ ns
    norm_num [product, World.abYY, World.M, World.Q, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, Geo.flip, flip, row, S]
  · refine witness (Geo.flip_valid a) (Geo.flip_valid b) rfl rfl ba ?_ neq'
    norm_num [product, World.RbYY, World.M, Site.J, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, Geo.flip, flip, row, A, B]
  · refine witness a b rfl rfl ab ?_ neq
    norm_num [product, World.RaYY, World.M, Site.J, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, row, A, B]
  · refine witness a b rfl rfl ab ?_ neq
    norm_num [product, Site.C, Site.V, Site.S, Site.lam, Site.rho, Site.alpha, Site.ret,
      Site.B, World.k, row, A, B]
  · refine witness a b rfl rfl ab ?_ neq
    norm_num [product, Site.C, Site.V, Site.S, Site.lam, Site.rho, Site.alpha, Site.ret,
      Site.B, World.k, row, A, B]

end Three.Coordinate
