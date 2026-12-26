import FengWangKac.MomentNearBasic

/-!
# Polynomial moment production away from the pair diagonal

The singular majorant from the ordered pair estimate vanishes at
large velocity outside the diagonal cutoff. Its remaining contribution
is bounded independently of the density. Retaining a negative moment
will pay for the contribution inside the cutoff.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.MomentGrowth

def farCost (n : ℕ) := radius n ^ (n+1) * (2 * ((n:ℝ)+3) * radius n + 1)

def farMajor (n : ℕ) (v w : Velocity) :=
  farCost n + bracket v ^ (n+1) * (bracket w ^ 2 / 32 - 1 / 4)

private theorem far_singular (R : ℝ) (z : Velocity) :
    (1 - fluxCutoff 2 z) * singular R z ≤ 1 := by
  have hχ := fluxCutoff_nonneg 2 z
  by_cases h : bracket z ≤ 2
  · simp [fluxCutoff_one h]
  have hz : 1 ≤ ‖z‖^2 := by nlinarith [bracket_sq z]
  refine (mul_le_of_le_one_left (singular_nonneg _ _) (by linarith only [hχ])).trans ?_
  by_cases hm : z ∈ closedBall (0 : Velocity) R
  · rw [singular,indicator_of_mem hm]
    exact inv_le_one_of_one_le₀ hz
  · simp [singular,hm]

theorem far_major (n : ℕ) (v w : Velocity) :
    (1 - fluxCutoff 2 (v-w)) * major n (radius n) v w ≤ farMajor n v w := by
  let χ := fluxCutoff 2 (v-w)
  let S := singular (radius n / bracket v) (v-w)
  let B := 2 * ((n:ℝ)+3) * radius n
  let r := bracket v
  have hr : 0 < r := bracket_pos v
  have hR := radius_pos n
  have hB : 0 ≤ B := by unfold B; positivity
  have hχ : 0 ≤ χ := fluxCutoff_nonneg _ _
  have hχ' : χ ≤ 1 := fluxCutoff_le_one _ _
  have he : 2 * ((n:ℝ)+3) * (bracket w^2 / radius n) = bracket w^2/32 := by
    unfold radius
    field_simp
    ring
  rw [major,mul_add (2 * ((n:ℝ)+3)),he,farMajor]
  suffices hu : r^(n+1) * (B*((1-χ)*S) + χ*(1/4 - bracket w^2/32)) ≤
      radius n ^ (n+1) * (B+1) by
    unfold B S r χ at hu
    unfold farCost
    linarith only [hu]
  rcases le_total r (radius n) with h | h
  · have h₁ := mul_le_of_le_one_right hB (show (1-χ)*S ≤ 1 from far_singular _ _)
    have h₂ : χ*(1/4 - bracket w^2/32) ≤ 1 := by
      exact (mul_le_of_le_one_right hχ (by nlinarith [sq_nonneg (bracket w)])).trans hχ'
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_pos hr _).le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h _) (by positivity))
  · have hz : (1-χ)*S = 0 := by
      by_cases hm : v-w ∈ closedBall (0 : Velocity) (radius n / bracket v)
      · rw [mem_closedBall,dist_zero_right] at hm
        have hn := hm.trans ((div_le_one hr).mpr h)
        have hh : bracket (v-w) ≤ 2 := by nlinarith [bracket_sq (v-w), norm_nonneg (v-w)]
        simp [χ,fluxCutoff_one hh]
      · simp [S,singular,hm]
    have hcut : χ*(1/4 - bracket w^2/32) ≤ 0 := by
      by_cases hu : 2 * 2 ≤ bracket (v-w)
      · simp [χ,fluxCutoff_zero zero_lt_two hu]
      have hn := (norm_le_bracket (v-w)).trans (le_of_not_ge hu)
      have hw : 3 ≤ bracket w := by
        unfold r radius at h
        linarith only [h,hn,bracket_le_dist_add v w,Nat.cast_nonneg (α := ℝ) n]
      exact mul_nonpos_of_nonneg_of_nonpos hχ (by nlinarith only [hw])
    rw [hz,mul_zero,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos hr _).le hcut).trans (by positivity)

theorem far_pair (n : ℕ) {v w : Velocity} (hne : v ≠ w) :
    (1 - fluxCutoff 2 (v-w)) * (directed n v w + directed n w v) ≤
      farMajor n v w + farMajor n w v := by
  refine (mul_le_mul_of_nonneg_left (pair_bound n (radius_pos n) hne)
    (sub_nonneg.mpr (fluxCutoff_le_one 2 (v-w)))).trans ?_
  rw [mul_add]
  exact add_le_add (far_major n v w) (by rw [cutoff_swap v w]; exact far_major n w v)

end FengWangKac.MomentGrowth
