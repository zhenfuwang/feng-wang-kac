import FengWangKac.BoltzmannTransversePeakFrame

/-! # Converting the resolved return to the angular deficit at a maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

theorem weighted (hγ : VerySoft γ) (hg : Partners f g x X M B j ρ) (ξ : Spin) :
    Spread.weight γ ξ * g (partner x ξ) ≤ (M*X)^3 * f (partner x ξ) := by
  have h := hg.nonneg (partner x ξ)
  have hp := h.trans (hg.minor _)
  rcases h.eq_or_lt with h'|h'
  · rw [← h',mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hg.range) _) hp
  have he := hg.support _ h'
  rw [distance] at he
  refine mul_le_mul ?_ (hg.minor _) h (pow_nonneg (zero_le_one.trans hg.range) _)
  rw [Spread.weight,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (abs_nonneg _) he (by linarith [hγ.2] : 0 ≤ -γ)).trans
    (Real.rpow_le_rpow_of_exponent_le hg.range (by push_cast; linarith [hγ.1]))

theorem deficit_le (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j ρ) (hγ : VerySoft γ) (s : ℝ) (i : Fin n) :
    7/16*f x - (M*X)^3 * deficit γ f x s ≤
      ∫ ξ, value γ f g x (center s i) ξ ∂spinLaw γ := by
  rw [value_eq hf hc hm hg γ s i]
  have hd : Decay.Background f (f x) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have h₁ : Continuous (recoil s) :=
    continuous_const.smul (spoke_continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ht,he⟩ := partner_volume γ x hg.measurable hg.mass.integrable
  have hp := hf.pos x
  have hw := hg.amount
  rw [← he] at hw
  have hh := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 7/8*f x)
  have hi := deficit_int hγ hd x s
  refine (sub_le_sub (le_trans (le_of_eq (by ring)) hh) le_rfl).trans ?_
  unfold deficit
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (ht.const_mul _) (hi.const_mul _)]
  refine integral_mono ((ht.const_mul _).sub (hi.const_mul _)) (value_int hf hc hm hg γ h₁) fun ξ => ?_
  have h₀ := mul_le_mul_of_nonneg_left (weighted hγ hg ξ)
    (sub_nonneg.mpr (hm (x+recoil s ξ)))
  simp only [value]
  linarith only [h₀]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
