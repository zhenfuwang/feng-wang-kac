import FengWangKac.BoltzmannRightPeakRadial

/-! # The exact time increment of an exponential velocity average -/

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

open Backward

theorem increment (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : 0 < r) (ξ₁ : Velocity) :
    IntegrableOn (fun y => Backward.average (flux b γ (u y)) ξ₁ r) (Ioc s t) ∧
      Backward.average (u t) ξ₁ r - Backward.average (u s) ξ₁ r =
        ∫ y in Ioc s t, Backward.average (flux b γ (u y)) ξ₁ r := by
  let W := fun p : ℝ × Velocity => probe ξ₁ r p.2 * flux b γ (u p.1) p.2
  have hi : Integrable W ((volume.restrict (Ioc s t)).prod volume) :=
    (StrongLimit.subinterval hl hs ht).bdd_mul
      ((probe_meas ξ₁ r).comp measurable_snd).aestronglyMeasurable
      ⟨1,fun p => probe_norm hr ξ₁ p.2⟩
  refine ⟨hi.integral_prod_left,?_⟩
  unfold Backward.average
  rw [← integral_sub (average_int hr (hl.density t (hs.trans ht)).integrable ξ₁)
    (average_int hr (hl.density s hs).integrable ξ₁),← integral_prod W hi,integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [StrongLimit.mild_sub hl hs ht] with v hv
  rw [← mul_sub,hv,← integral_const_mul]

theorem balance (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : 0 < r) (ξ₁ : Velocity)
    (h : Expected (volume.restrict (Ioc s t)) Z₁ K)
    (hh : ∀ᵐ y ∂volume.restrict (Ioc s t),
      -(Backward.average (flux b γ (u y)) ξ₁ r) ≤ Z₁ y) :
    Backward.average (u s) ξ₁ r ≤ Backward.average (u t) ξ₁ r + K := by
  obtain ⟨hi,he⟩ := increment hl hs ht hr ξ₁
  have ht' := (integral_mono_ae hi.neg h.integrable hh).trans h.le
  simp only [Pi.neg_apply] at ht'
  rw [integral_neg,← he] at ht'
  linarith only [ht']

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
