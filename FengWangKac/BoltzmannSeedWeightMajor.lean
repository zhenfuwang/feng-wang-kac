import FengWangKac.BoltzmannSeedWeightIntervals
import FengWangKac.BoltzmannUniformScoreJoint

/-! # Uniform integral bounds after passage to the lower limit -/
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
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

open PolynomialLimit

theorem limit_intervals (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ i : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ K > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N →
      ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ s t, δ ≤ s → s ≤ t →
        (∫⁻ r in Ioc s t, limitCost j S φ r) ≤ ENNReal.ofReal (K*(1+(t-s))) := by
  obtain ⟨i,hi⟩ := intervals h₀ hb j
  refine ⟨i,fun I hI δ hδ N => ?_⟩
  obtain ⟨K,hK,h⟩ := hi I hI δ hδ N
  refine ⟨K,hK,?_⟩
  intro γ f S hγ hi he hm φ hφ s t hs' hst
  have hs := hδ.le.trans hs'
  have ha := hφ.tendsto_atTop.eventually (h S hγ hi he hm)
  refine (lintegral_liminf_le (μ := volume.restrict (Ioc s t))
    (truncated_meas j S φ)).trans
    (liminf_le_of_frequently_le (ha.frequently.mono fun n hn => ?_))
  have hi : IntegrableOn (PolynomialLimit.dissipation j S (φ n)) (Ioc s t) :=
    (PolynomialLimit.dissipation_continuous j S (φ n)
      (hs.trans hst)).integrableOn_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs))
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc s t)] PolynomialLimit.dissipation j S (φ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact PolynomialLimit.dissipation_nonneg j S _ (hs.trans hr.1.le)
  have hh := ENNReal.ofReal_le_ofReal (hn s t hs' hst)
  rw [intervalIntegral.integral_of_le hst,ofReal_integral_eq_lintegral_ofReal hi hn'] at hh
  exact (lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le _) _).trans hh

theorem major_intervals (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ i : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ B > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N →
      ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ s t, δ ≤ s → s ≤ t →
        Expected (volume.restrict (Ioc s t)) (WeightedEndpoint.major j S φ) (B*(1+(t-s))) := by
  obtain ⟨i,hi⟩ := limit_intervals h₀ hb (j+21)
  refine ⟨i,fun I hI δ hδ N => ?_⟩
  obtain ⟨K,hK,h⟩ := hi I hI δ hδ N
  refine ⟨2+K,by positivity,?_⟩
  intro γ f S hγ hi he hm φ hφ s t hs hst
  have hp := sub_nonneg.mpr hst
  have ha : Expected (volume.restrict (Ioc s t)) (fun _ => 2) (2*(t-s)) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,mul_comm]
  have hb' : Expected (volume.restrict (Ioc s t)) (fun r => (limitCost (j+21) S φ r).toReal)
      (K*(1+(t-s))) := expected_extended (limit_meas _ _ _).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (by positivity)
    ((lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans (h S hγ hi he hm hφ s t hs hst))
  exact (ha.add hb').trans (by linarith)

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
