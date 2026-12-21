import Three.Marginal
import Three.Inverse

/-! The rational example. Labels 2,3 are retained. Both worlds have
independent single-recipient copying into 3 and a shared outsider source.
The late coefficient is 1/4 at both sites in both worlds. -/

noncomputable section
namespace Three.Example

def Left : World :=
  ⟨1/3, ⟨3/11, 0, 1/4, 9/32, false, false⟩,
        ⟨1/3, 7/16, 1/4, 1/4, false, false⟩, true⟩
def Right : World :=
  ⟨1/2, ⟨2/11, 0, 1/4, 1/4, false, false⟩,
        ⟨1/2, 1/3, 1/4, 9/32, false, false⟩, true⟩

theorem left_valid : Left.Valid := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Left]

theorem right_valid : Right.Valid := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Right]

theorem pairs : PairEq Left Right := by
  constructor <;>
    norm_num [World.YY, World.M, Site.A, Site.O, Site.L, Site.U, Site.V, Site.S, Site.lam,
      Site.rho, Site.alpha, Site.ret, Site.B, World.k, Left, Right]

/-- Five singles, ten pairs and ten triple laws match exactly. -/
theorem small : ThroughThree (mass Left) (mass Right) :=
  pairs_to_triples left_valid right_valid pairs

def target (m : Law) : ℝ := measure m signT signT unitT signT signT

theorem values : target (mass Left) = 166 / 2816 ∧ target (mass Right) = 169 / 2816 := by
  unfold target
  rw [fourth left_valid, fourth right_valid]
  norm_num [World.RaYY, World.M, Site.J, Site.U, Site.V, Site.S, Site.lam, Site.rho,
    Site.alpha, Site.ret, Site.B, World.k, Left, Right]

theorem gap : target (mass Right) - target (mass Left) = 3 / 2816 := by
  rw [values.1, values.2]
  norm_num

theorem sharp_order :
    Left.Valid ∧ Right.Valid ∧ Criterion Left ∧ Criterion Right ∧ ¬ Left.Physical Right ∧
    ThroughThree (mass Left) (mass Right) ∧ mass Left ≠ mass Right := by
  refine ⟨left_valid, right_valid, Or.inl rfl, Or.inl rfl, ?_, small, ?_⟩
  · intro e
    have h := e.x
    norm_num [Left, Right] at h
  · intro e
    have h := gap
    rw [e] at h
    norm_num at h

end Three.Example
