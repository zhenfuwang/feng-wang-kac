import FengWangKac.BoltzmannEntropyCompactLipschitz
import FengWangKac.BoltzmannHSLCap
import FengWangKac.BoltzmannAngularVariance

/-! # Uniform absolute continuity of the cutoff angular laws -/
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

theorem angular_tails (hb : b.Cutoff) (hε : 0 < ε) :
    ∃ N > (0:ℝ), ∀ e : Direction, Expected surface
      (fun σ => max (angleDensity b e σ-N) 0) ε := by
  let H := fun (n : ℕ) c => max (b.mass⁻¹ * b c-((n:ℝ)+1)) 0
  have hm (e : Direction) (n : ℕ) : Measurable (fun σ => H n (dot e σ)) :=
    ((measurable_angleDensity b e).sub measurable_const).max measurable_const
  have h (e : Direction) (n : ℕ) (σ : Direction) :
      ‖H n (dot e σ)‖ ≤ angleDensity b e σ := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) (angleDensity_nonneg hb e σ)
  have ht : Tendsto (fun n => ∫ σ, H n (dot pole σ) ∂surface) atTop
      (𝓝 (∫ _ : Direction, (0:ℝ) ∂surface)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hm pole n).aestronglyMeasurable)
      (angleDensity_integrable hb pole) (fun n => ae_of_all _ (h pole n)) (ae_of_all _ fun σ => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (angleDensity b pole σ))] with n hn
    exact (max_eq_right (sub_nonpos.mpr (hn.trans (le_add_of_nonneg_right zero_le_one)))).symm
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨(n:ℝ)+1,by positivity,fun e =>
    ⟨(angleDensity_integrable hb e).mono' (hm e n).aestronglyMeasurable (ae_of_all _ (h e n)),?_⟩⟩
  exact (angular_integral (H n) e pole).le.trans hn.le

theorem angular_small (hb : b.Cutoff) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (e : Direction) (A : Set Direction), MeasurableSet A →
      surface.real A ≤ δ → (angleLaw b e).real A ≤ ε := by
  obtain ⟨N,hN,h⟩ := angular_tails hb (half_pos hε)
  refine ⟨(ε/2)/N,by positivity,fun e A hm hA => ?_⟩
  haveI := angleLaw_prob hb e
  have he : (angleLaw b e).real A = ∫ σ, A.indicator (fun _ => (1:ℝ)) σ ∂angleLaw b e := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have hi := (integrable_indicator_iff hm).mpr
    (integrable_const (μ := surface) N).integrableOn
  rw [he,integral_angleLaw hb]
  have hj := ((integrable_angleLaw hb e _).mp
    ((integrable_indicator_iff hm).mpr (integrable_const (μ := angleLaw b e) (1:ℝ)).integrableOn))
  refine (integral_mono hj ((h e).integrable.add hi) (fun σ => ?_)).trans ?_
  · rw [Pi.add_apply,smul_eq_mul]
    by_cases ha : σ ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem ha,mul_one]
      linarith only [le_max_left (angleDensity b e σ-N) 0]
    rw [indicator_of_notMem ha,indicator_of_notMem ha,mul_zero,add_zero]
    exact le_max_right _ _
  simp only [Pi.add_apply]
  rw [integral_add (h e).integrable hi,integral_indicator hm,setIntegral_const,smul_eq_mul]
  linarith only [(h e).le,(le_div_iff₀ hN).mp hA]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
