import FengWangKac.BoltzmannRightPeakEscape

/-! # An integrated upper bound for the loss of local mass -/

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

open Fisher

theorem travel (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : A = -2-γ)
    (hd : 0 < δ) (hu : δ ≤ 1) (hν : ν₀ < δ) (h : Split A δ ε k)
    (he : 0 < ε) (hk : 0 < k) (hi : Action b γ u)
    (hs : 0 ≤ s) (hst : s ≤ t) (hτ : t-s ≤ H*r^A) (hr : 0 < r) (ξ₁ : Velocity) :
    Backward.average (u s) ξ₁ r ≤ Backward.average (u t) ξ₁ r +
      (k*(∫ y in Ioc s t, Mismatch.diss b γ (u y)) + ε*H*escapeFactor b δ f)*r^2 := by
  let B := ε*((r⁻¹)^A * escapeFactor b δ f * r^2)
  let Z := fun y => k*r^2 * Mismatch.diss b γ (u y) + B
  have hv := (hi.window hs t).const_mul (k*r^2)
  have hw : IntegrableOn (fun _ => B) (Ioc s t) := integrable_const _
  refine balance hl hs hst hr ξ₁ (Z₁ := Z) ⟨hv.add hw,?_⟩ ?_
  · unfold Z
    rw [integral_add hv hw,integral_const_mul,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le hst]
    have hB : 0 ≤ B := by have := escapeFactor_nn b δ f; unfold B; positivity
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ hB)) ?_
    unfold B
    rw [Real.inv_rpow hr.le]
    have hp : 0 < r^A := by positivity
    exact le_of_eq (by field_simp)
  · have hx : Ioc s t ⊆ Ioi (0:ℝ) := fun _ hy => hs.trans_lt hy.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hx hi.slices] with y hy hy'
    have hy₀ := hs.trans hy.1.le
    exact escape hl hy₀ (hf y hy₀) hb ha hd hu hν h he hk hy' hr ξ₁

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
