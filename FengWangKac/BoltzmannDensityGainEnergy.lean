import FengWangKac.BoltzmannDensityGainStep

/-! # Fisher energy of the disjoint smooth density layers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace DensityGain
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open Fisher.LocalCap.Nested.Endpoint.Polynomial
variable {ξ : Velocity} {j₀ : ℕ} {g₀ : ℝ → ℝ} {g₁ : ℕ → Velocity → ℝ}
variable {p₁ p₂ Z₁ W₃ : ℝ}

theorem clip_derivative (hM : 0 < M) (hg : ContDiff ℝ 1 g) (v : Velocity) :
    fderiv ℝ (clip M g) v = deriv step (g v/M) • fderiv ℝ g v := by
  have hh := (hg.differentiable le_rfl v).hasFDerivAt.const_smul M⁻¹
  have hh' : HasFDerivAt (fun w => g w/M) (M⁻¹ • fderiv ℝ g v) v := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using hh
  have h₁ := (step_smooth.differentiable le_rfl (g v/M)).hasDerivAt.comp_hasFDerivAt v hh'
  have h₂ := (h₁.const_smul M).fderiv
  simp only [Function.comp_def,smul_smul] at h₂
  convert h₂ using 1
  congr 1
  field_simp

theorem energy (hM : 0 < M) (hg : ContDiff ℝ 1 g) (hk : ∀ y, ‖deriv step y‖ ≤ K)
    (v : Velocity) : energyDensity (clip M g) v ≤ K^2*energyDensity g v := by
  rw [energyDensity,clip_derivative hM hg,norm_smul,mul_pow,energyDensity]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hk _) _) (sq_nonneg _)

theorem outside (hM : 0 < M) (hg : ContDiff ℝ 1 g)
    (hv : g v ∉ Icc M (2*M)) : energyDensity (clip M g) v = 0 := by
  have he : g v/M ∉ Icc (1:ℝ) 2 := by
    rw [mem_Icc,le_div_iff₀ hM,div_le_iff₀ hM,one_mul]
    exact hv
  rw [energyDensity,clip_derivative hM hg,slope_zero he,zero_smul,norm_zero]
  norm_num

theorem separate (hg : ContDiff ℝ 1 g) (hk : ∀ y, ‖deriv step y‖ ≤ K)
    (n : ℕ) (v : Velocity) :
    (∑ i ∈ Finset.range n, energyDensity (clip (4^i) g) v) ≤ K^2*energyDensity g v := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,energyDensity]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : g v ∈ Icc (4^n) (2*4^n)
    · have hh (i : ℕ) (hi : i ∈ Finset.range n) : energyDensity (clip (4^i) g) v = 0 := by
        apply outside (by positivity) hg
        intro hv
        have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Finset.mem_range.mp hi)
        rw [pow_succ] at he
        linarith only [h.1,hv.2,he,show (0:ℝ) < 4^i by positivity]
      rw [Finset.sum_eq_zero hh,zero_add]
      exact energy (by positivity) hg hk v
    rw [outside (by positivity) hg h,add_zero]
    exact ih

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
