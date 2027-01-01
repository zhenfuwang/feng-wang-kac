import FengWangKac.BoltzmannLocalFisherJensen

/-! # The gradient of the smoothed root uses energy only in a doubled ball -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

theorem smooth_energy_int (hf : Density f) (hg : SobolevSlice f G₃) (n : ℕ) :
    Integrable (energyDensity (approx n (amplitude f))) := by
  have hi : Integrable (approx n (field G₃)) := by
    rw [approx,convolve_eq]
    exact (field_int hg).integrable_convolution _ (kernel_density n).integrable
  refine hi.mono' (((smooth_root hf n).continuous_fderiv le_rfl).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ energyDensity (approx n (amplitude f)) v from sq_nonneg _)]
  exact averaged_field hf hg n v

theorem energy_ball (hf : Density f) (hg : SobolevSlice f G₃)
    (hn : Sharp.Sobolev.radius n ≤ R) (x : Velocity) :
    (∫ v in closedBall x R, energyDensity (approx n (amplitude f)) v) ≤
      ∫ v in closedBall x (2*R), field G₃ v := by
  let B := ∫ v in closedBall x (2*R), field G₃ v
  let P := fun p : Pair => Sharp.Sobolev.kernel n p.1 * field G₃ (p.2-p.1)
  have hk := kernel_density n
  have hm : Measurable P := (hk.measurable.comp measurable_fst).mul
    ((hg.measurable.norm.pow_const 2).comp (measurable_snd.sub measurable_fst))
  have hp (p : Pair) : 0 ≤ P p := mul_nonneg (hk.nonneg _) (sq_nonneg _)
  have hi : Expected volume (fun z => Sharp.Sobolev.kernel n z * B) B :=
    ⟨hk.integrable.mul_const _,by rw [integral_mul_const,hk.mass,one_mul]⟩
  have h : Expected (volume.prod (volume.restrict (closedBall x R))) P B := by
    refine Fisher.Temporal.joint hm hp hi (ae_of_all _ fun z => ?_)
    change Expected (volume.restrict (closedBall x R))
      (fun v => Sharp.Sobolev.kernel n z * field G₃ (v-z)) (Sharp.Sobolev.kernel n z * B)
    refine ⟨(((field_int hg).comp_sub_right z).const_mul (Sharp.Sobolev.kernel n z)).integrableOn,?_⟩
    rw [integral_const_mul]
    by_cases hz : Sharp.Sobolev.kernel n z = 0
    · rw [hz,zero_mul,zero_mul]
    have hs : z ∈ Function.support (Sharp.Sobolev.kernel n) := hz
    rw [Sharp.Sobolev.kernel,(Sharp.Sobolev.bump n).support_normed_eq,mem_ball,dist_zero_right] at hs
    exact mul_le_mul_of_nonneg_left (shift_integral (field_int hg) (fun _ => sq_nonneg _)
      (hs.le.trans hn) x) (hk.nonneg _)
  refine (integral_mono (smooth_energy_int hf hg n).integrableOn
    h.integrable.integral_prod_right (fun v => ?_)).trans
      ((integral_prod_symm _ h.integrable).symm.trans_le h.le)
  exact (averaged_field hf hg n v).trans_eq (Comparison.GradientChaos.change (field G₃) n v)

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
