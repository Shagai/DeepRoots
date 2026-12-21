import Three.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change of channel coordinates. Each usable timing/reversal pair corresponds
to exactly one oriented channel, including the two perfect endpoints. -/

noncomputable section
namespace Three

structure Instrument where
  early : ℝ
  error : ℝ

structure Instrument.Valid (z : Instrument) : Prop where
  u0 : 0 < z.early
  u1 : z.early ≤ 1
  e0 : 0 ≤ z.error
  e1 : z.error ≤ 1
  usable : 1 - 2 * z.error ≠ 0

def Instrument.gain (z : Instrument) : ℝ := 1 - 2 * z.error

def Instrument.use (z : Instrument) (r t : ℝ) (member : Bool) : Site :=
  ⟨r, t, |z.gain| * (1 - z.early), |z.gain| * z.early, member, decide (z.gain < 0)⟩

def Site.channel (i : Site) : Instrument :=
  ⟨i.d / (i.c + i.d), (1 - i.S * (i.c + i.d)) / 2⟩

variable {i : Site} {z : Instrument} {r t : ℝ} {m : Bool}

theorem Instrument.sum (z : Instrument) (r t : ℝ) (m : Bool) :
    (z.use r t m).c + (z.use r t m).d = |z.gain| := by
  unfold use
  dsimp
  ring

theorem Instrument.valid_use (hz : z.Valid) (hr : 0 < r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (m : Bool) : (z.use r t m).Valid := by
  refine ⟨hr, hr', ht, ht', mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hz.u1),
    mul_pos (abs_pos.mpr hz.usable) hz.u0, ?_⟩
  rw [sum]
  unfold gain
  rw [abs_le]
  constructor <;> linarith [hz.e0, hz.e1]

theorem Instrument.boundary (hz : z.Valid) (r t : ℝ) (m : Bool) :
    ((z.use r t m).c = 0 ↔ z.early = 1) ∧
    ((z.use r t m).c + (z.use r t m).d = 1 ↔ z.error = 0 ∨ z.error = 1) := by
  constructor
  · have hg : |z.gain| ≠ 0 := (abs_pos.mpr hz.usable).ne'
    simp [use, hg, sub_eq_zero]
    exact eq_comm
  · rw [sum]
    unfold gain
    rcases le_total 0 (1 - 2 * z.error) with h | h
    · rw [abs_of_nonneg h]
      constructor
      · intro he
        exact Or.inl (by linarith)
      · rintro (he | he) <;> linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro he
        exact Or.inr (by linarith)
      · rintro (he | he) <;> linarith

theorem Instrument.decode (hz : z.Valid) (r t : ℝ) (m : Bool) :
    (z.use r t m).channel = z := by
  have hg : |z.gain| ≠ 0 := (abs_pos.mpr hz.usable).ne'
  have he : (z.use r t m).S * |z.gain| = z.gain := by
    by_cases h : z.gain < 0
    · simp [use, Site.S, h, abs_of_neg h]
    · simp [use, Site.S, h, abs_of_nonneg (le_of_not_gt h)]
  unfold Site.channel
  rw [sum, he, show (z.use r t m).d = |z.gain| * z.early from rfl,
    mul_div_cancel_left₀ _ hg, show (1 - z.gain) / 2 = z.error by unfold gain; ring]

lemma Site.total_pos (hi : i.Valid) : 0 < i.c + i.d := add_pos_of_nonneg_of_pos hi.c0 hi.d0

lemma Site.gain (i : Site) : i.channel.gain = i.S * (i.c + i.d) := by
  simp only [Instrument.gain, channel]
  ring

theorem Site.valid_channel (hi : i.Valid) : i.channel.Valid := by
  have hq := Site.total_pos hi
  refine ⟨div_pos hi.d0 hq, (div_le_one hq).mpr (by linarith [hi.c0]), ?_, ?_, ?_⟩
  · cases h : i.neg <;> simp only [channel, S, h, Bool.false_eq_true, if_true, if_false] <;>
      linarith [hi.cap]
  · cases h : i.neg <;> simp only [channel, S, h, Bool.false_eq_true, if_true, if_false] <;>
      linarith [hi.cap]
  · change i.channel.gain ≠ 0
    rw [gain]
    exact mul_ne_zero (by cases h : i.neg <;> simp [S, h]) hq.ne'

theorem Site.encode (hi : i.Valid) : i.channel.use i.r i.t i.mem = i := by
  have h := Site.total_pos hi
  have ha : |i.channel.gain| = i.c + i.d := by
    rw [gain, abs_mul, abs_of_pos h]
    cases e : i.neg <;> simp [S, e]
  have hn : decide (i.channel.gain < 0) = i.neg := by
    rw [gain]
    cases e : i.neg <;> simp [S, e, not_lt.mpr h.le]
    linarith
  have hd : (i.c + i.d) * i.channel.early = i.d := by
    rw [channel]
    dsimp
    field_simp
  unfold Instrument.use
  rw [ha, hn, mul_sub, mul_one, hd, add_sub_cancel_right]

end Three
