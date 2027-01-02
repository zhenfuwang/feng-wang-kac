import FengWangKac.BoltzmannEntropyCompactOscillation
import FengWangKac.BoltzmannAppendixWindow

/-! # Removing the Gaussian probe without a common derivative bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem blur_error (hf : LogSlice f c C a A L) (hd : 0 < d) (v : Velocity) :
    |blur d f v-f v| ≤ firstPrice C a L 0 * (2*√d) := by
  have h := (noise_bound hd).scale (slice_first hf 0).nonneg
  refine (noise_error hf.density hd v).trans (h.mono ?_ (fun _ => abs_nonneg _) ?_).le
  · have := hf.continuous
    fun_prop
  intro z
  simpa only [sub_right_comm v z v,sub_self,zero_sub,norm_neg] using
    Appendix.slice_lipschitz hf (v-z) v

theorem shift_int [IsProbabilityMeasure μ] (hf : LogSlice f c C a A L) (z : Velocity) :
    Integrable (fun v => f (v-z)) μ := by
  refine Integrable.of_bound (hf.continuous.comp (continuous_id.sub
    continuous_const)).aestronglyMeasurable C (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (hf.density.pos _).le]
  exact (hf.bounds.upper _).trans (mul_le_of_le_one_right hf.bounds.upper_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.bounds.decay.le)
      (sq_nonneg _))))

theorem paired_error [IsProbabilityMeasure μ] (hf : LogSlice f c C a A L)
    (hd : 0 < d) (z : Velocity) :
    |(∫ v, smear d (velocityLaw f) (v-z) ∂μ) - ∫ v, f (v-z) ∂μ| ≤
      firstPrice C a L 0 * (2*√d) := by
  have hi : Integrable (fun v => blur d f (v-z)) μ :=
    Integrable.of_bound ((blur_continuous hf.density hd).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable _
      (ae_of_all _ fun _ => blur_bound hf.density hd _)
  unfold Relaxation.blur at hi
  rw [← integral_sub hi (shift_int hf z),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := firstPrice C a L 0 * (2*√d)) (ae_of_all _ (fun v => ?_))).trans_eq (by simp)
  exact blur_error hf hd (v-z)

theorem remove [IsProbabilityMeasure μ] (hf : LogSlice f c C a A L)
    (hc : Expected volume (cross (velocityLaw f) μ z) ε) :
    |(∫ v, f (v-z) ∂μ) - ∫ v, f v ∂μ| ≤ factor*ε := by
  haveI := velocityLaw_prob hf.density
  let K := firstPrice C a L 0
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨r,hr,h⟩ := choose_length (4*K) hη
  have hd := pow_pos hr 2
  have h₁ := paired_error (μ := μ) hf hd z
  have h₂ := paired_error (μ := μ) hf hd 0
  have h₃ := compare_filtered hd hc
  simp only [sub_zero,Real.sqrt_sq hr.le] at h₁ h₂
  rw [abs_le] at *
  unfold K at h
  constructor <;> linarith

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
