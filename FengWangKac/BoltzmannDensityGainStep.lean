import FengWangKac.BoltzmannMixedWindowGlobal
import FengWangKac.BoltzmannUniformScoreJoint

/-! # Smooth truncations of the square root at separated levels -/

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

def step (x : ℝ) := smoothTransition (x-1)

theorem step_smooth : ContDiff ℝ 1 step :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem step_zero (h : y ≤ 1) : step y = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem step_one (h : 2 ≤ y) : step y = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ y-1)

theorem step_le (h : 0 ≤ y) : step y ≤ y := by
  rcases le_total y 1 with h'|h'
  · rwa [step_zero h']
  exact (smoothTransition.le_one _).trans h'

theorem slope_zero (h : y ∉ Icc (1:ℝ) 2) : deriv step y = 0 := by
  rcases lt_or_ge y 1 with hy|hy
  · have hh : step =ᶠ[𝓝 y] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds hy).mono fun z hz => step_zero (le_of_lt hz)
    rw [hh.deriv_eq,deriv_const']
  have hh : step =ᶠ[𝓝 y] (fun _ => (1:ℝ)) :=
    (lt_mem_nhds (show 2 < y from lt_of_not_ge fun h' => h ⟨hy,h'⟩)).mono
      fun z hz => step_one (le_of_lt hz)
  rw [hh.deriv_eq,deriv_const']

theorem slope_bound : ∃ K > (0:ℝ), ∀ y, ‖deriv step y‖ ≤ K := by
  have hc := step_smooth.continuous_deriv le_rfl
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 1,one_pos.trans_le (le_max_right _ _),fun y => ?_⟩
  by_cases hy : y ∈ Icc (1:ℝ) 2
  · exact (hK _ hy).trans (le_max_left _ _)
  rw [slope_zero hy,norm_zero]
  exact zero_le_one.trans (le_max_right _ _)

def clip (M : ℝ) (g : Velocity → ℝ) (v : Velocity) := M*step (g v/M)

theorem clip_c1 (hg : ContDiff ℝ 1 g) (M : ℝ) : ContDiff ℝ 1 (clip M g) :=
  contDiff_const.mul (step_smooth.comp (hg.div_const M))

theorem clip_square (hM : 0 < M) (hg : 0 ≤ g v) : clip M g v ^ 2 ≤ g v ^ 2 := by
  have hp : 0 ≤ clip M g v := mul_nonneg hM.le (smoothTransition.nonneg _)
  exact pow_le_pow_left₀ hp ((mul_le_mul_of_nonneg_left (step_le (div_nonneg hg hM.le))
    hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')) 2

theorem clip_exact (hM : 0 < M) (h : 2*M ≤ g v) : clip M g v = M := by
  rw [clip,step_one ((le_div_iff₀ hM).mpr h),mul_one]

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
