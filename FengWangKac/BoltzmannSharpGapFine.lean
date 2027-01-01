import FengWangKac.BoltzmannSharpGapIncrement

/-! # Arbitrarily small total cost on sufficiently short intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

/-- One increasing function bounds the cost of every short interval
whose right endpoint is in E. Its total increase can be made arbitrarily small. -/
def Fine (E : Set ℝ) (θ T : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ V : ℝ → ℝ, MonotoneOn V (Icc 0 T) ∧
    V T - V 0 ≤ ε ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ T → t ∈ E → t-s ≤ δ → (t-s)^θ ≤ V t - V s

theorem scale {β : ℝ} (hθ : θ < 1) (ha : 0 < a) (hN : 0 < N) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, 2*N ≤ a^β*r^(θ-1) := by
  let δ := (2*N/a^β)^((θ-1)⁻¹)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun r hr => ?_⟩
  have hl := Real.rpow_le_rpow_of_nonpos hr.1 hr.2 (sub_nonpos.mpr hθ.le)
  unfold δ at hl
  rw [Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hθ.ne)] at hl
  exact (div_le_iff₀' (by positivity)).mp hl

def price (F : ℝ → ℝ) (N t : ℝ) := ∫ r in (0:ℝ)..t, excess F N r

theorem price_inc (hi : IntegrableOn F (Icc 0 T)) (N : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    price F N t - price F N s = ∫ r in s..t, excess F N r := by
  have h₁ := (excess_int hi N).mono_set (Icc_subset_Icc_right (hst.trans ht))
  have h₂ := (excess_int hi N).mono_set (Icc_subset_Icc hs ht)
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr h₁
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr h₂
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm

theorem price_mono (hi : IntegrableOn F (Icc 0 T)) (N : ℝ) :
    MonotoneOn (price F N) (Icc 0 T) := by
  intro s hs t ht hst
  rw [← sub_nonneg,price_inc hi N hs.1 hst ht.2]
  exact intervalIntegral.integral_nonneg hst (fun _ _ => le_max_right _ _)

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
