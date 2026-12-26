import FengWangKac.MomentRadialDecay

/-!
# The symmetrized Landau action on polynomial moments

We write the moment order as n + 4 and factor it out of the generator.
Ordering the two brackets gives a negative radial term. A shrinking
ball around the collision diagonal separates the singular positive
contribution from a term involving only the second moment.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

/-- The contribution at the first velocity after dividing by the order. -/
def directed (n : ℕ) (v w : Velocity) : ℝ :=
  ((n : ℝ) + 2) * bracket v ^ n * ⟪v,coulomb (v-w) v⟫_ℝ -
    2 * bracket v ^ (n+2) * ((bracket v ^ 2 - bracket w ^ 2) / ‖v-w‖ ^ 3)

def singular (R : ℝ) : Velocity → ℝ :=
  (closedBall (0 : Velocity) R).indicator (fun z => (‖z‖ ^ 2)⁻¹)

theorem singular_nonneg (R : ℝ) (z : Velocity) : 0 ≤ singular R z :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem singular_mass {R : ℝ} (hR : 0 < R) :
    (∫ z, singular R z) = R * ∫ z, fluxSingularity z := by
  have he (z : Velocity) : singular R z = (R⁻¹)^2 * fluxSingularity (R⁻¹ • z) := by
    have h : R⁻¹ • z ∈ closedBall (0 : Velocity) 1 ↔ z ∈ closedBall (0 : Velocity) R := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hR,mul_one,mem_closedBall,dist_zero_right]
    by_cases hz : z ∈ closedBall (0 : Velocity) R
    · rw [singular,fluxSingularity,indicator_of_mem hz,indicator_of_mem (h.mpr hz),
        norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,mul_inv_rev]
      rw [mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
    · rw [singular,fluxSingularity,indicator_of_notMem hz,indicator_of_notMem (mt h.mp hz),mul_zero]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ _ _ (hR := inv_nonneg.mpr hR.le),
    smul_eq_mul]
  simp only [Velocity,finrank_euclideanSpace_fin]
  field_simp

/-- A factor of s² is absorbed by the second moment off the ball of
radius R/r, and by r² on that ball. -/
private theorem split {R r s : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    {z : Velocity} (hz : 0 < ‖z‖) :
    s ^ 2 / ‖z‖ ≤ r * (s ^ 2 / R + R * singular (R/r) z) := by
  rcases le_total ‖z‖ (R/r) with h | h
  · have hm : z ∈ closedBall (0 : Velocity) (R/r) := by simpa using h
    rw [mul_add,singular,indicator_of_mem hm]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h₀ := (le_div_iff₀ hr).mp h
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hsr 2) hz.le).trans ?_
    field_simp
    linarith only [h₀]
  · rw [mul_add]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hr.le (mul_nonneg hR.le (singular_nonneg _ _)))
    have h₀ := (div_le_iff₀ hr).mp h
    field_simp
    linarith only [h₀]

private theorem radial {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (ht : 0 < t) (hd : t ≤ r + s) (n : ℕ) :
    r ^ n * ((r ^ 2 - 2 * s ^ 2) / t) ≤
      2 * (r ^ (n+2) - s ^ (n+2)) * ((r ^ 2 - s ^ 2) / t ^ 3) := by
  have h₀ : 0 ≤ r ^ 2 - s ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsr _)
  have h₁ : r ^ n * (r ^ 2 - s ^ 2) ≤ r ^ (n+2) - s ^ (n+2) := by
    rw [pow_add,pow_add,mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs.le hsr n) (sq_nonneg _)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ zero_le_two) (div_nonneg h₀ (by positivity)))
  have h₂ : (r ^ 2 - 2 * s ^ 2) * t ^ 2 ≤ 2 * (r ^ 2 - s ^ 2) ^ 2 := by
    calc
      _ ≤ 2 * (r-s) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right
        (by linarith only [sq_nonneg (r - 2*s)]) (sq_nonneg _)
      _ ≤ 2 * (r-s) ^ 2 * (r+s) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.le hd _) (by positivity)
      _ = _ := by ring
  field_simp
  linarith only [h₂]

private theorem quadratic_le (v w : Velocity) :
    ⟪v,coulomb (v-w) v⟫_ℝ ≤ bracket w ^ 2 / ‖v-w‖ := by
  have he : cross (v-w) v = cross (v-w) w :=
    sub_eq_zero.mp (by rw [← map_sub, cross_self_eq_zero])
  rw [coulomb_quadratic,he,← coulomb_quadratic]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc,← sq,bracket_sq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

private theorem quadratic_le_self (w v : Velocity) :
    ⟪w,coulomb (w-v) w⟫_ℝ ≤ bracket w ^ 2 / ‖v-w‖ := by
  rw [norm_sub_rev]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc,← sq,bracket_sq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

private theorem ordered {v w : Velocity} (hne : v ≠ w) (ho : bracket w ≤ bracket v) (n : ℕ) :
    directed n v w + directed n w v ≤
      2 * ((n:ℝ) + 3) * bracket v ^ n * (bracket w ^ 2 / ‖v-w‖) -
        bracket v ^ (n+1) / 2 := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have ht := norm_sub_pos_iff.mpr hne
  have hd := (norm_sub_le v w).trans (add_le_add (norm_le_bracket _) (norm_le_bracket _))
  have h₀ := radial hv hw ho ht hd n
  have h₁ := mul_le_mul_of_nonneg_left (quadratic_le v w)
    (by positivity : 0 ≤ ((n:ℝ) + 2) * bracket v ^ n)
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le ho n) (by positivity : 0 ≤ (n:ℝ) + 2))
    (quadratic_le_self w v) (coulomb_nonneg _ _) (by positivity)
  have h₃ : bracket v / 2 ≤ bracket v ^ 2 / ‖v-w‖ := by
    field_simp
    linarith only [hd,ho]
  rw [directed,directed,norm_sub_rev w v,pow_succ (bracket v) n]
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left h₃ (pow_pos hv n).le]

def major (n : ℕ) (R : ℝ) (v w : Velocity) : ℝ :=
  bracket v ^ (n+1) * (2 * ((n:ℝ) + 3) *
    (bracket w ^ 2 / R + R * singular (R / bracket v) (v-w)) - 1 / 4)

private theorem ordered_major {v w : Velocity} (hne : v ≠ w) (ho : bracket w ≤ bracket v)
    (n : ℕ) {R : ℝ} (hR : 0 < R) :
    directed n v w + directed n w v ≤ major n R v w + major n R w v := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have ht := norm_sub_pos_iff.mpr hne
  have h₁ := mul_le_mul_of_nonneg_left (split hR hv hw ho ht)
    (by positivity : 0 ≤ 2 * ((n:ℝ) + 3) * bracket v ^ n)
  have h₂ : 0 ≤ bracket w ^ (n+1) * (2 * ((n:ℝ) + 3) *
      (bracket v ^ 2 / R + R * singular (R / bracket w) (w-v))) := by
    have := singular_nonneg (R / bracket w) (w-v)
    positivity
  have h₃ := pow_le_pow_left₀ hw.le ho (n+1)
  apply (ordered hne ho n).trans
  unfold major
  simp only [pow_succ _ n,div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem pair_bound (n : ℕ) {R : ℝ} (hR : 0 < R) {v w : Velocity} (hne : v ≠ w) :
    directed n v w + directed n w v ≤ major n R v w + major n R w v := by
  rcases le_total (bracket w) (bracket v) with h | h
  · exact ordered_major hne h n hR
  · rw [add_comm,add_comm (major _ _ _ _)]
    exact ordered_major hne.symm h n hR

end FengWangKac.MomentGrowth
