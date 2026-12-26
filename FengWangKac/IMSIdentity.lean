import FengWangKac.IMSDissipation

/-!
# Integrated IMS formula

The density balance of Section 5.3 gives the exact dissipation correction
after integration, including when one of the branch masses is zero.
-/

noncomputable section

open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ} {K δ C : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

/-- The excess relative dissipation created by the localization. -/
def imsCorrection (ρ σ F : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  4 * (collisionForm V (fun i => particleGradient ρ i V) +
    collisionForm V (fun i => particleGradient σ i V)) * F V / N

theorem SmoothPartition.dissipation_identity (s : SmoothPartition f δ C ρ σ)
    (h : EntropyPair F G) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : Continuous (logGradient f)) (hp : HasWeakRelativeScore F f P)
    (hi : Integrable (dissipationDensity F P)) :
    Integrable (imsCorrection ρ σ F) ∧
    imsMass ρ F * dissipation (imsDensity ρ F) (imsScore ρ P) +
      imsMass σ F * dissipation (imsDensity σ F) (imsScore σ P) =
      dissipation F P + (∫ V, imsCorrection ρ σ F V) ∧
    (∫ V, imsCorrection ρ σ F V) ∈ Set.Icc 0 (4 * C / (N : ℝ) ^ 2) := by
  obtain ⟨h₀,h₁,hle⟩ := s.dissipation_le h hs hg hp hi
  have ha := h₀.const_mul (imsMass ρ F)
  have hb := h₁.const_mul (imsMass σ F)
  have he : Integrable (imsCorrection ρ σ F) := by
    refine ((ha.add hb).sub hi).congr ?_
    filter_upwards [s.dissipation_density_balance h P] with V hv
    exact sub_eq_iff_eq_add'.mpr hv
  have heq := integral_congr_ae (s.dissipation_density_balance h P)
  change _ = ∫ V, dissipationDensity F P V + imsCorrection ρ σ F V at heq
  rw [integral_add ha hb, integral_const_mul, integral_const_mul, integral_add hi he] at heq
  refine ⟨he, heq, integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [h.nonneg] with V hv
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (collisionForm_nonneg _ _) (collisionForm_nonneg _ _))) hv)
      (Nat.cast_nonneg _)
  · unfold dissipation at hle
    rw [heq] at hle
    exact le_of_add_le_add_left hle

end FengWangKac
