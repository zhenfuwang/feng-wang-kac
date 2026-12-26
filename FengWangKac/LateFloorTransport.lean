import FengWangKac.LateFloorCubic

/-!
# Cost of translating a lower barrier

Along the tube joining a bounded starting center to v, the ellipticity
is at least a constant times ⟨v⟩⁻³ and the translation speed is at
most a constant times ⟨v⟩. Completing a square costs ⟨v⟩⁵ in the
exponential damping rate.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac.LateFloor

private theorem quadratic {k X L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hx : X^2 ≤ k*L) (z : ℝ) : X*z < k*z^2 + L := by
  apply lt_of_mul_lt_mul_left _ hk.le
  nlinarith only [hx,sq_nonneg (k*z - X),mul_pos hk hL,sq_nonneg (k*z)]

private theorem strict {k z q r m h T X : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hm : 0 < m) (hz : 0 < z) (hq : m * (r^2-z) ≤ q)
    (hx : 6*h + 6*T + 24*m ≤ X) (hcost : X^2 ≤ k*(24*m*r^2)) :
    -k*z^3 + 6*z^2*h < 24*z*q - 6*z^2*T := by
  have h := quadratic hk (by positivity : 0 < 24*m*r^2) hcost z
  linarith only [mul_lt_mul_of_pos_left h hz,
    mul_le_mul_of_nonneg_right hx (sq_nonneg z),mul_le_mul_of_nonneg_left hq hz.le]

variable {τ C c d r : ℝ} {v y : Velocity}

def speed (τ : ℝ) (y v : Velocity) := τ⁻¹ • (v-y)

theorem arrival (hτ : 0 < τ) (y v : Velocity) : center y (speed τ y v) τ = v := by
  rw [center,speed,smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
  abel

theorem speed_bound (hτ : 0 < τ) (hy : ‖y‖ ≤ 3) (v : Velocity) :
    ‖speed τ y v‖ ≤ 4/τ * bracket v := by
  rw [speed,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hτ).le,← div_eq_inv_mul,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hτ.le
  linarith only [norm_sub_le v y,hy,norm_le_bracket v,bracket_ge_one v]

theorem tube_bound (hτ : 0 < τ) (hy : ‖y‖ ≤ 3) (v : Velocity)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ τ) (x : Velocity)
    (hx : ‖x - center y (speed τ y v) s‖ ≤ 1) :
    bracket x ≤ 9 * bracket v := by
  let w := speed τ y v
  have hw : ‖s • w‖ ≤ 4 * bracket v := by
    rw [norm_smul,Real.norm_of_nonneg hs]
    refine (mul_le_mul hs' (speed_bound hτ hy v) (norm_nonneg _) hτ.le).trans_eq ?_
    field_simp
  have he : bracket y ≤ 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [bracket_sq]
    nlinarith [norm_nonneg y]
  apply (bracket_le_dist_add x (center y w s)).trans
  have hz := bracket_le_dist_add (center y w s) y
  rw [center,add_sub_cancel_left] at hz
  exact (add_le_add hx hz).trans (by linarith only [he,hw,bracket_ge_one v])

theorem bubble_strict (hτ : 0 < τ) (hC : 0 < C) (hc : 0 < c) (hr : 0 < r)
    (hr' : r ≤ 1) :
    ∃ K > (0:ℝ), ∀ {d : ℝ}, 0 < d → ∀ y : Velocity, ‖y‖ ≤ 3 → ∀ v : Velocity,
      ∀ s, 0 < s → s ≤ τ → ∀ x : Velocity, ∀ S : DiffusionFrame,
        (∀ p, c / bracket x^3 * ‖p‖^2 ≤ frameQuadratic S p) →
        (∀ p, frameQuadratic S p ≤ C * ‖p‖^2) →
        0 < bubble d r (K * bracket v^5) y (speed τ y v) s x →
        deriv (fun t => bubble d r (K * bracket v^5) y (speed τ y v) t x) s <
          frameLaplacian S (bubble d r (K * bracket v^5) y (speed τ y v) s) x := by
  let a := c/9^3
  let B := 6*(4/τ) + 6*(3*C) + 24*a
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := by unfold B; positivity
  let K := B^2 / (24*a*r^2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro d hd y hy v s hs hs' x S hl hu hb
  let w := speed τ y v
  let Y := x - center y w s
  let b := bracket v
  have hb₁ : 1 ≤ b := bracket_ge_one _
  have hb₀ : 0 < b := bracket_pos _
  have hz : 0 < r^2 - ‖Y‖^2 := by
    by_contra! h
    have h₁ : (r^2 - ‖Y‖^2)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    exact hb.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos hd (exp_pos _)).le h₁)
  have hY : ‖Y‖ ≤ 1 := (le_of_sq_le_sq (sub_pos.mp hz).le hr.le).trans hr'
  have hm : 0 < a / b^3 := by positivity
  have hq : a/b^3 * (r^2 - (r^2 - ‖Y‖^2)) ≤ frameQuadratic S Y := by
    rw [sub_sub_cancel]
    apply le_trans _ (hl Y)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show a / b^3 = c / (9*b)^3 by unfold a; ring]
    exact div_le_div_of_nonneg_left hc.le (pow_pos (bracket_pos x) _)
      (pow_le_pow_left₀ (bracket_pos x).le (tube_bound hτ hy v hs.le hs' x hY) _)
  have hi : ⟪Y,w⟫_ℝ ≤ 4/τ*b :=
    (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hY).trans (speed_bound hτ hy v))
  have hx : 6*⟪Y,w⟫_ℝ + 6*frameTrace S + 24*(a/b^3) ≤ B*b := by
    have ht := (InitialBarrier.trace_bound S hu).trans
      (le_mul_of_one_le_right (by positivity) hb₁)
    have ha' := (div_le_self ha.le (one_le_pow₀ (n := 3) hb₁)).trans
      (le_mul_of_one_le_right ha.le hb₁)
    unfold B
    linarith only [hi,ht,ha']
  have he : (B*b)^2 ≤ K*b^5 * (24*(a/b^3)*r^2) := by
    unfold K
    exact le_of_eq (by field_simp)
  rw [(bubble_time d r (K*bracket v^5) y w s x).deriv,bubble_laplacian]
  exact mul_lt_mul_of_pos_left (strict hr (by positivity) hm hz hq hx he) (by positivity)

end FengWangKac.LateFloor
