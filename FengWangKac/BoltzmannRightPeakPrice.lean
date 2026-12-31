import FengWangKac.BoltzmannRightPeakSplit
import FengWangKac.BoltzmannRightPeakMixed

/-! # Paying for a collision by the defect and a small angular cost -/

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

def splitPrice (f : Velocity → ℝ) (ξ : Velocity) (r A δ ε k : ℝ) (x : Event) :=
  k*r^2 * remainder 1 f x + ε * mixed f ξ r A δ x

theorem splitPrice_nn (hf : PositiveDensity f) (hr : 0 < r) (he : 0 < ε) (hk : 0 < k)
    (ξ : Velocity) (A δ : ℝ) (x : Event) : 0 ≤ splitPrice f ξ r A δ ε k x :=
  add_nonneg (mul_nonneg (by positivity) (remainder_nonneg hf _ _))
    (mul_nonneg he.le (mixed_nn hf hr _ _ _ _))

theorem splitPrice_meas (hf : Measurable f) (ξ : Velocity) (r A δ ε k : ℝ) :
    Measurable (splitPrice f ξ r A δ ε k) :=
  ((Mismatch.measurable hf 1).const_mul _).add ((mixed_meas hf _ _ _ _).const_mul _)

theorem splitPrice_drop (h : Split A δ ε k) (he : 0 < ε) (hk : 0 < k) (hf : PositiveDensity f)
    (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1) (ξ : Velocity) (x : Event)
    (hx : product f f (after x) ≤ product f f (before x)) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤ splitPrice f ξ r A δ ε k x := by
  have ht := mul_nonneg (rpow_nonneg (arccos_nonneg (cosine x.1 x.2)) δ)
    (probe_pos ξ r x.1.1).le
  apply h.drop he hk hr hd (speed_nonneg _) (product_pos hf _) hx ht
    ((sub_le_self _ (probe_pos _ _ _).le).trans (probe_le hr _ _))
  have hh := outgoing_drop hr hd hu ξ x.1 x.2
  rw [deflection,mul_rpow (speed_nonneg _) (arccos_nonneg _)] at hh
  rw [mul_rpow (by positivity) (speed_nonneg _)]
  exact hh.trans_eq (by ring)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
