import FengWangKac.BoltzmannHardFrequency

/-! # Controlling the outgoing energy imbalance by the scattering cosine -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def imbalance (p : Pair) := ‖p.1‖^2 - ‖p.2‖^2

theorem imbalance_inner (p : Pair) :
    imbalance p = ⟪p.1+p.2,relative p⟫_ℝ := by
  rw [imbalance,relative,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm p.2 p.1]
  ring

theorem outgoing_imbalance (p : Pair) (σ : Direction) :
    imbalance (outgoing p σ) =
      speed p ^ 2 * cosine p σ + 2 * speed p * ⟪p.2,(σ : Velocity)⟫_ℝ := by
  have he : p.1 + p.2 = speed p • (incoming p : Velocity) + (2:ℝ) • p.2 := by
    rw [relative_eq,relative]
    module
  rw [imbalance_inner,momentum,relative_outgoing,he,real_inner_smul_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,cosine]
  ring

theorem speed_energy_error (p : Pair) :
    |speed p ^ 2 - energy p| ≤ 2 * √(energy p) * ‖p.2‖ := by
  have hv : ‖p.1‖ ≤ √(energy p) := (le_sqrt (norm_nonneg _) (energy_nonneg _)).mpr
    (le_add_of_nonneg_right (sq_nonneg _))
  have he : speed p ^ 2 - energy p = -(2 * ⟪p.1,p.2⟫_ℝ) := by
    rw [speed,relative,norm_sub_sq_real,energy]
    ring
  rw [he,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (by norm_num)

theorem speed_sqrt_bound (p : Pair) : speed p ≤ 2 * √(energy p) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (energy_nonneg _)]
  linarith only [speed_sq p,energy_nonneg p]

theorem imbalance_error (p : Pair) (σ : Direction) :
    |imbalance (outgoing p σ) - energy p * cosine p σ| ≤
      6 * √(energy p * ‖p.2‖^2) := by
  rw [outgoing_imbalance,sqrt_mul (energy_nonneg p),sqrt_sq (norm_nonneg _)]
  rw [show speed p ^ 2 * cosine p σ + 2 * speed p * ⟪p.2,(σ : Velocity)⟫_ℝ -
      energy p * cosine p σ = (speed p ^ 2 - energy p) * cosine p σ +
      2 * speed p * ⟪p.2,(σ : Velocity)⟫_ℝ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (speed_nonneg p))]
  have h₁ := mul_le_mul (speed_energy_error p) (abs_cosine p σ)
    (abs_nonneg _) (by positivity)
  have h₂ := abs_real_inner_le_norm p.2 (σ : Velocity)
  rw [unit_norm,mul_one] at h₂
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left (speed_sqrt_bound p)
    (by norm_num : (0:ℝ) ≤ 2)) h₂ (abs_nonneg _) (by positivity)
  linarith only [h₁,h₃]

theorem outgoing_product (p : Pair) (σ : Direction) :
    (energy p)^2 * (1 - cosine p σ ^ 2) / 4 -
      3 * energy p * √(energy p * ‖p.2‖^2) ≤
      ‖(outgoing p σ).1‖^2 * ‖(outgoing p σ).2‖^2 := by
  let U := energy p
  let h := imbalance (outgoing p σ)
  let q := U * cosine p σ
  have he : ‖(outgoing p σ).1‖^2 + ‖(outgoing p σ).2‖^2 = U := energy_outgoing _ _
  have ht : |h| ≤ U := by
    unfold h imbalance
    exact abs_le.mpr ⟨by linarith [sq_nonneg ‖(outgoing p σ).1‖],
      by linarith [sq_nonneg ‖(outgoing p σ).2‖]⟩
  have hq : |q| ≤ U := by
    rw [show q = U * cosine p σ from rfl,abs_mul,abs_of_nonneg (energy_nonneg p)]
    exact mul_le_of_le_one_right (energy_nonneg _) (abs_cosine p σ)
  have ha : |h+q| ≤ 2*U := (abs_add_le _ _).trans (by linarith)
  have hd := mul_le_mul (imbalance_error p σ) ha (abs_nonneg _) (by positivity)
  have hh : h^2 - q^2 ≤ 6*√(energy p * ‖p.2‖^2) * (2*U) := by
    rw [sq_sub_sq]
    exact (le_abs_self _).trans (by rw [mul_comm (h+q),abs_mul]; exact hd)
  have hp : 4 * (‖(outgoing p σ).1‖^2 * ‖(outgoing p σ).2‖^2) = U^2 - h^2 := by
    rw [← he]
    unfold h imbalance
    ring
  unfold q at hh
  unfold U at hh hp
  linarith only [hp,hh]

end FengWangKac.Boltzmann
