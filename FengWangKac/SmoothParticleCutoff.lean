import FengWangKac.SmoothParticleScore

/-!
# Cost of a squared spatial cutoff

For every positive tolerance the localized absolute dissipation is
bounded by the weighted dissipation with a slightly enlarged coefficient,
plus a multiple of the cutoff energy. The estimate also holds on the
zero set without dividing by the cutoff there.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.SmoothParticle
open KacEntropyYoung

variable {N : ℕ} {u ρ : Configuration N → ℝ} {ψ : ℝ → ℝ} {δ p : ℝ}

def gradients (ρ : Configuration N → ℝ) (V : Configuration N) (i : Fin N) :=
  particleGradient ρ i V

theorem square_cost_bound (hδ : 0 < δ) (ρ : Configuration N → ℝ)
    (P : Configuration N → Configuration N) (V : Configuration N) :
    ρ V ^ 2 * collisionForm V (imsScore ρ P V) ≤
      (1 + δ) * ρ V ^ 2 * collisionForm V (P V) +
      (4 / δ + 4) * collisionForm V (gradients ρ V) := by
  by_cases hz : ρ V = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_mul,zero_add]
    exact mul_nonneg (by positivity) (collisionForm_nonneg _ _)
  have he : ρ V • imsScore ρ P V = ρ V • P V + (2 : ℝ) • gradients ρ V := by
    funext i
    simp only [imsScore,gradients,Pi.smul_apply,Pi.add_apply,smul_add,smul_smul,
      show ρ V * (2 / ρ V) = 2 by field_simp]
  rw [← ims_collisionForm_smul,he,expand]
  linarith only [(abs_le.mp (absorb hδ V (P V) (gradients ρ V) (ρ V) 2)).2]

def cutoffEnergy (ψ : ℝ → ℝ) (ρ : Configuration N → ℝ) : Configuration N → ℝ :=
  (tsupport (ψ ∘ energy)).indicator fun V => collisionForm V (gradients ρ V)

theorem cost_bound (hn : 0 < N) (hδ : 0 < δ) (hψ : Differentiable ℝ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hp : 0 < p) (ρ : Configuration N → ℝ)
    {U : ℝ} (hu : ∀ V, 0 ≤ u V ∧ u V ≤ U) (V : Configuration N) :
    p * dissipationDensity (localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p)
      (score ψ ρ u) V ≤
    (1 + δ) * ((ψ (energy V) * ρ V ^ 2) * dissipationDensity u (field u) V) +
      (4 / δ + 4) * U * cutoffEnergy ψ ρ V := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hv := hb (energy V) ((Nat.cast_nonneg _).trans (energy_ge_count _))
  have h₀ := (hu V).1
  have h₁ : 0 ≤ ψ (energy V) * u V / N := by
    exact div_nonneg (mul_nonneg hv.1 h₀) (Nat.cast_nonneg _)
  have h₂ : ψ (energy V) * u V / N ≤ U :=
    (div_le_self (mul_nonneg hv.1 h₀) hN).trans
      ((mul_le_of_le_one_left h₀ hv.2).trans (hu V).2)
  rw [score_cost hψ,mul_div_cancel₀ _ hp.ne']
  unfold cutoffEnergy
  by_cases hs : V ∈ tsupport (ψ ∘ energy)
  · rw [indicator_of_mem hs]
    have h := mul_le_mul_of_nonneg_right (square_cost_bound hδ ρ (field u) V) h₁
    have hk := mul_le_mul_of_nonneg_left h₂ (mul_nonneg
      (by positivity : (0 : ℝ) ≤ 4 / δ + 4) (collisionForm_nonneg V (gradients ρ V)))
    simp only [dissipationDensity, Pi.mul_apply, Pi.pow_apply]
    simp only [div_eq_mul_inv] at h hk ⊢
    linarith only [h,hk]
  · have hz : ψ (energy V) = 0 := (image_eq_zero_of_notMem_tsupport hs : (ψ ∘ energy) V = 0)
    simp [indicator_of_notMem hs,hz]

end FengWangKac.SmoothParticle
