import FengWangKac.BoltzmannRightPeakReverse

/-! # Estimating the outward flux of a localized mass -/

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

open Backward Fisher

def escapeFactor (b : Angular) (δ : ℝ) (f : Velocity → ℝ) :=
  angleMoment b δ * information f * unitSize f

theorem info_nn (f : Velocity → ℝ) : 0 ≤ information f :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem escapeFactor_nn (b : Angular) (δ : ℝ) (f : Velocity → ℝ) : 0 ≤ escapeFactor b δ f :=
  mul_nonneg (mul_nonneg (angleMoment_nonneg _ _) (info_nn _)) (unit_pos _).le

theorem escape (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : A = -2-γ)
    (hd : 0 < δ) (hu : δ ≤ 1) (hν : ν₀ < δ) (h : Split A δ ε k)
    (he : 0 < ε) (hk : 0 < k)
    (hi : Integrable (remainder 1 (u t)) (full b γ).law)
    (hr : 0 < r) (ξ₁ : Velocity) :
    -Backward.average (flux b γ (u t)) ξ₁ r ≤
      k*r^2 * Mismatch.diss b γ (u t) + ε*((r⁻¹)^A * escapeFactor b δ f * r^2) := by
  have hl' := mixed_bound hb hν hf (hl.density _ ht).measurable (info_nn f)
    (hardy_frequency hl ht ha) ξ₁ hr
  have hv : Integrable (splitPrice (u t) ξ₁ r A δ ε k) (full b γ).law :=
    (hi.const_mul (k*r^2)).add (hl'.integrable.const_mul ε)
  rw [flux_eq]
  refine (split_flux h he hk hf hr hd hu (hl.difference_integrable ht) hv).trans ?_
  unfold splitPrice
  rw [integral_add (hi.const_mul _) (hl'.integrable.const_mul _),integral_const_mul,
    integral_const_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl'.le.trans ?_) he.le)
  have hp := angleMoment_nonneg b δ
  have hm := info_nn f
  exact (mul_le_mul_of_nonneg_left (average_ceiling hl ht hr ξ₁) (by positivity)).trans_eq
    (by unfold escapeFactor; ring)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
