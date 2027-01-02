import FengWangKac.BoltzmannTransversePeakDeficit
import FengWangKac.BoltzmannTransversePeakPacking

/-! # Finite averaging over the resolved angular grid -/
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

theorem grid_sum (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j 0) (hγ : VerySoft γ)
    (hr : 0 < r) (he : 2*r ≤ π/2) (hθ : ∀ i, θ i ∈ slot r i)
    (hw : Resolves f x (region M X r) (mesh M r n)) :
    unitVol * (mesh M r n)^3 *
      (∑ p : Fin n × Fin n, (7/16*f x - (M*X)^3 * deficit γ f x (θ p.1))) ≤
      ∫ w, g w * sectionValue f x (region M X r) (mesh M r n) w := by
  let R := region M X r
  let a := mesh M r n
  have hM := hg.radius
  have hX := hg.size
  have hh := (window_expected hf hc x R).integrable
  have hj := (hg.toDistribution.pair hh (window_meas hc _ _) R a).1
  obtain ⟨hi,hi'⟩ := partner_volume γ x (hg.measurable.mul (section_meas hc x R a)) hj
  let V := fun p : Fin n × Fin n => value γ f g x (center (θ p.1) p.2)
  have hv (p) (_ : p ∈ Finset.univ) : Integrable (V p) (spinLaw γ) :=
    value_int hf hc hm hg _ (center_continuous _ _)
  have hp := unitVol_pos
  have ha : 0 ≤ a := by unfold a mesh; positivity
  have hs : (∑ p : Fin n × Fin n, (7/16*f x - (M*X)^3 * deficit γ f x (θ p.1))) ≤
      ∑ p, ∫ ξ, V p ξ ∂spinLaw γ :=
    Finset.sum_le_sum fun p _ => deficit_le hf hc hm hg hγ _ _
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ unitVol*a^3)) ?_
  rw [← integral_finset_sum _ hv,← integral_const_mul,← hi']
  refine integral_mono ((integrable_finset_sum _ hv).const_mul _) hi fun ξ => ?_
  change unitVol*a^3 * (∑ p, V p ξ) ≤
    Spread.weight γ ξ * (g (partner x ξ) * sectionValue f x R a (partner x ξ))
  rcases (hg.nonneg (partner x ξ)).eq_or_lt with h|h
  · simp [V,value,← h]
  have h₁ := hg.support _ h
  have h₂ := hg.away _ h
  rw [distance] at h₁ h₂
  have ht := packing hf hc hr he hθ hM hX h₁
    ((div_le_div_of_nonneg_right hX (by positivity : 0 ≤ M)).trans h₂) hw
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (Spread.weight_nonneg γ ξ) h.le))
  simp only [Finset.mul_sum,V,value,a]
  exact Finset.sum_congr rfl fun p _ => by ring

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
