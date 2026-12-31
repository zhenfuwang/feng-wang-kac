import FengWangKac.BoltzmannRightPeakAngular

/-! # Estimating the angular term at the Hardy exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

open Backward

theorem mixed_bound (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < δ)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hn : 0 ≤ K) (hB : Frequency γ A f K) (ξ₁ : Velocity) (hr : 0 < r) :
    Expected (full b γ).law (mixed f ξ₁ r A δ)
      ((r⁻¹)^A * angleMoment b δ * K * Backward.average f ξ₁ r) := by
  have hp := RightPeak.pair_estimate hf hm hn hB ξ₁ hr
  have hc : 0 ≤ (r⁻¹)^A := by positivity
  let a := angleMoment b δ
  have he : Expected events (fun x => full b γ x * mixed f ξ₁ r A δ x)
      (a * ((r⁻¹)^A * (K * Backward.average f ξ₁ r))) := by
    refine Fisher.Temporal.joint ((full b γ).measurable.mul (mixed_meas hm ξ₁ r A δ))
      (fun x => mul_nonneg ((full b γ).nonneg _) (mixed_nn hf hr _ _ _ _))
      ((hp.scale hc).scale (angleMoment_nonneg b δ)) (ae_of_all _ fun p => ?_)
    have hq : Expected surface (fun σ => powerWeight b δ (dot (incoming p) σ)) a :=
      ⟨hb.power_integrable ha _,(angleMoment_eq b δ _).le⟩
    rw [mul_comm (angleMoment b δ)]
    refine (hq.scale (mul_nonneg hc (Backward.pair_nn hf γ A ξ₁ r p))).mono
      ((((full b γ).measurable.mul (mixed_meas hm ξ₁ r A δ)).comp measurable_prodMk_left))
      (fun σ => mul_nonneg ((full b γ).nonneg _) (mixed_nn hf hr _ _ _ _))
      (mixed_le hf hr b γ A δ ξ₁ p)
  change Expected (full b γ).pair.law _ _
  refine ⟨(full b γ).pair.law_integrable.mpr he.integrable,?_⟩
  rw [Jump.law_integral]
  exact he.le.trans_eq (by unfold a; ring)

theorem hardy_frequency (hl : S.Limit φ u) (ht : 0 ≤ t) (ha : A = -2-γ) :
    Frequency γ A (u t) (Fisher.information f) := by
  intro v
  convert inverse_of_limit hl ht v using 1
  funext w
  rw [show γ + A = -2 by linarith, Real.rpow_neg (speed_nonneg _),rpow_two]
  simp only [speed,relative,inverse,norm_sub_rev v w]

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
