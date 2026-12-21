import Three.Kernel

/-!
# Averaging the reference source at a fixed realized reference sign

The weights on D are (1 + x R D) / 2. Two affine products suffice, one
for the ordinary means and one for the shared-source correction. The
assumption of at most one recipient enters the two joint moments.
-/

noncomputable section
namespace Three.Expansion

def avg (x R : ℝ) (u : ℝ → ℝ) : ℝ :=
  ((1 + x * R) * u 1 + (1 - x * R) * u (-1)) / 2

theorem avg_add_mul (x R c : ℝ) (u v : ℝ → ℝ) :
    avg x R (fun D => u D + c * v D) = avg x R u + c * avg x R v := by
  unfold avg
  ring

/-- Mean of (a + b u)(c + d v) from the means of u, v and u v. -/
def bilinear (a b c d m n k : ℝ) : ℝ := a * c + b * c * m + a * d * n + b * d * k

theorem avg_affine (x R a b c d : ℝ) (u v : ℝ → ℝ) :
    avg x R (fun D => (a + b * u D) * (c + d * v D)) =
      bilinear a b c d (avg x R u) (avg x R v) (avg x R (fun D => u D * v D)) := by
  unfold avg bilinear
  ring

theorem avg_m (x R : ℝ) (i : Site) :
    avg x R (fun D => i.m D R) = R * i.B x := by
  unfold avg Site.m Site.B
  ring

theorem avg_active (x R : ℝ) (i : Site) :
    avg x R (fun D => active i D R) = R * i.J x := by
  unfold avg active Site.J
  ring

theorem avg_m_joint {p : World} (hp : p.Valid) {R : ℝ} (hR : R * R = 1) :
    avg p.x R (fun D => p.a.m D R * p.b.m D R) = p.k := by
  unfold avg Site.m World.k
  rcases hp.one with h | h
  · rw [h]
    linear_combination p.b.t * p.a.r * p.x * hR
  · rw [h]
    linear_combination p.a.t * p.b.r * p.x * hR

theorem avg_active_joint {p : World} (hp : p.Valid) {R : ℝ} (hR : R * R = 1) :
    avg p.x R (fun D => active p.a D R * active p.b D R) = p.Q := by
  unfold avg active World.Q
  rcases hp.one with h | h
  · rw [h]
    linear_combination p.b.t * p.x * hR
  · rw [h]
    linear_combination p.a.t * p.x * hR

theorem avg_base {p : World} (hp : p.Valid) {R : ℝ} (hR : R * R = 1)
    (f g y z : ℝ) :
    avg p.x R (fun D => base p.a D R f y * base p.b D R g z) =
      bilinear (intercept p.a R f y) (slope p.a R f y)
        (intercept p.b R g z) (slope p.b R g z) (R * p.a.B p.x) (R * p.b.B p.x) p.k := by
  unfold base
  rw [avg_affine _ _ _ _ _ _ (fun D => p.a.m D R) (fun D => p.b.m D R),
      avg_m, avg_m, avg_m_joint hp hR]

theorem avg_correction {p : World} (hp : p.Valid) {R : ℝ} (hR : R * R = 1)
    (f g y z : ℝ) :
    avg p.x R (fun D => correction p.a D R f y * correction p.b D R g z) =
      y * p.a.S * (z * p.b.S) * bilinear 1 f 1 g (R * p.a.J p.x) (R * p.b.J p.x) p.Q := by
  have e := avg_affine p.x R 1 f 1 g (fun D => active p.a D R) (fun D => active p.b D R)
  rw [avg_active, avg_active, avg_active_joint hp hR] at e
  rw [← e]
  unfold avg correction
  ring

/-- Unscaled law in factored form. -/
def expanded (p : World) (R f g y z : ℝ) : ℝ :=
  bilinear (intercept p.a R f y) (slope p.a R f y)
    (intercept p.b R g z) (slope p.b R g z) (R * p.a.B p.x) (R * p.b.B p.x) p.k +
    p.M * (y * p.a.S * (z * p.b.S) *
      bilinear 1 f 1 g (R * p.a.J p.x) (R * p.b.J p.x) p.Q)

theorem raw_expanded {p : World} (hp : p.Valid) {R : ℝ} (hR : R * R = 1)
    (f g y z : ℝ) : raw p R f g y z = expanded p R f g y z / 32 := by
  calc
    _ = avg p.x R (fun D => product p D R f g y z) / 32 := by
      rw [raw, add_assoc (_ + _) _ _, given_sum hp (one_mul 1) hR,
        given_sum hp (show (-1 : ℝ) * (-1) = 1 by ring) hR, avg]
      ring
    _ = _ := by
      unfold product expanded
      rw [avg_add_mul _ _ p.M (fun D => base p.a D R f y * base p.b D R g z)
        (fun D => correction p.a D R f y * correction p.b D R g z),
        avg_base hp hR, avg_correction hp hR]

end Three.Expansion
