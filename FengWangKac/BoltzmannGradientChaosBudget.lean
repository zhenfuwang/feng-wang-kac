import FengWangKac.BoltzmannGradientChaosEndpoint
import FengWangKac.BoltzmannUniformScoreJoint

/-! # An interval budget for the physical weak gradient, uniform under time shifts -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open PolynomialLimit

def amount (ν₀ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) :=
  (t-s) + ∫ r in Ioc s t, endpoint ν₀ (u r)

theorem almost (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (hs : 0 ≤ s) (ht : s ≤ t) : ∀ᵐ r ∂volume.restrict (Ioc s t), Finite ν₀ (u r) := by
  obtain ⟨R,hR,h⟩ := bounds hl hb hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_left hs) (le_refl (volume : Measure ℝ)))
    (finite_cost 21 S φ (hs.trans ht))] with r hr hc
  exact (h r (hs.trans_lt hr.1) hc).1

theorem budget (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) :
    ∃ B > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (fun r => endpoint ν₀ (u r)) (B*(1+(t-s))) := by
  obtain ⟨R,hR,h⟩ := bounds hl hb hu
  obtain ⟨K,hK,hk⟩ := UniformScore.major_intervals 0 S hb
  refine ⟨R*K,by positivity,fun s t hs ht => ?_⟩
  rw [mul_assoc]
  refine ((hk φ s t hs ht).scale hR.le).mono_ae (endpoint_meas hl _)
    ((almost hl hb hu hs ht).mono fun _ hh => endpoint_nn hh) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_left hs) (le_refl (volume : Measure ℝ)))
    (finite_cost 21 S φ (hs.trans ht))] with r hr hc
  exact (h r (hs.trans_lt hr.1) hc).2

theorem value (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ r in Ioc s t, endpoint ν₀ (u r)) ≤ amount ν₀ u s t ∧ t-s ≤ amount ν₀ u s t :=
  ⟨le_add_of_nonneg_left (sub_nonneg.mpr ht),
    le_add_of_nonneg_right (integral_nonneg_of_ae
      ((almost hl hb hu hs ht).mono fun _ hh => endpoint_nn hh))⟩

theorem price_integral (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (hs : 0 ≤ s) (ht : s ≤ t) (hρ : 0 < ρ) (hσ : 0 ≤ σ₀) (he : γ+2+ν₀ = -σ₀) :
    (∫ r in Ioc s t, price γ ρ (u r)) ≤ ρ^(-σ₀) * amount ν₀ u s t := by
  obtain ⟨_,_,hi⟩ := budget hl hb hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (value hl hb hu hs ht).1
    (by positivity : 0 ≤ ρ^(-σ₀)))
  rw [← integral_const_mul]
  refine integral_mono_ae (price_int hl hs hρ t) ((hi s t hs ht).integrable.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,almost hl hb hu hs ht] with r hr hh
  exact domination hl (hs.trans hr.1.le) hρ hb.exponent.1.le hσ he hh

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
