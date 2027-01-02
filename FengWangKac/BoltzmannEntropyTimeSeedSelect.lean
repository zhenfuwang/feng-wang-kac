import FengWangKac.BoltzmannEntropyTimeSeedPersistent

/-! # A bounded entropy production slice in every prescribed window -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem lower (hf : LogSlice f c C a A L) (hj : Relaxation.moment 4 f ≤ J) :
    -(2*rootPrice J) ≤ boltzmannEntropy f := by
  have hr := EntropyCompact.root hf hj
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hr.le zero_le_two)) ?_
  rw [← integral_const_mul,← integral_neg]
  refine integral_mono (hr.integrable.const_mul 2).neg (LongTime.entropy_integrable hf) ?_
  intro v
  have hp := hf.density.pos v
  have h := gap_le hp.le zero_le_one (by norm_num)
  rw [rootGap,Real.sqrt_one,sub_sq,Real.sq_sqrt hp.le,ell,div_one] at h
  change -(2*√(f v)) ≤ log (f v) * f v
  linarith only [h,hp]

theorem upper (hf : LogSlice f c C a A L) (hu : ∀ v, f v ≤ M) :
    boltzmannEntropy f ≤ M := by
  refine (integral_mono (LongTime.entropy_integrable hf)
    (hf.density.integrable.const_mul M) (fun v => ?_)).trans_eq ?_
  · exact mul_le_mul_of_nonneg_right
      ((Real.log_le_sub_one_of_pos (hf.density.pos v)).trans (by linarith [hu v]))
      (hf.density.pos v).le
  rw [integral_const_mul,hf.density.mass,mul_one]

theorem select (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : 0 < δ) (ht : δ ≤ T) (hu' : ∀ v, u 0 v ≤ M) (hj : Relaxation.moment 4 (u δ) ≤ J) :
    ∃ s ∈ Icc (0:ℝ) δ, dissipationRate b γ (u s) ≤ (M+2*rootPrice J+1)/δ := by
  have hδ : δ ∈ Icc (0:ℝ) T := ⟨hd.le,ht⟩
  obtain ⟨hi,he⟩ := LongTime.entropy_balance hu hb hγ hδ
  rw [intervalIntegral.integral_of_le hd.le] at he
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le] at hi
  by_contra! h
  have hc := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hi measurableSet_Ioc
    (fun t ht => (h t (Ioc_subset_Icc_self ht)).le)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hd.le,smul_eq_mul,sub_zero,
    mul_div_cancel₀ _ hd.ne'] at hc
  linarith only [he,hc,lower (hu.slice _ hδ) hj,upper hu.initial hu']

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
