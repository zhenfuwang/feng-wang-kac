import FengWangKac.BoltzmannSharpPeakVariation
import FengWangKac.BoltzmannTailRegularityLate

/-! # Small integrals of the excess above a high level -/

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

def excess (F : ℝ → ℝ) (N t : ℝ) := max (F t-N) 0

theorem excess_int (hi : IntegrableOn F (Icc 0 T)) (N : ℝ) :
    IntegrableOn (excess F N) (Icc 0 T) :=
  (hi.sub (integrableOn_const (C := N) isCompact_Icc.measure_lt_top.ne)).pos_part

theorem small (hi : IntegrableOn F (Icc 0 T)) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ N > (0:ℝ), (∫ r in (0:ℝ)..T, excess F N r) < ε := by
  have ht : Tendsto (fun n : ℕ => ∫ r in Icc 0 T, excess F n r) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := volume.restrict (Icc 0 T)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun r => ‖F r‖)
      (fun n => (excess_int hi n).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      refine Eventually.of_forall fun r => ?_
      unfold excess
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (Nat.cast_nonneg _)).trans (Real.le_norm_self _)) (norm_nonneg _)
    refine Eventually.of_forall fun r => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F r))] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨n,by exact_mod_cast hn,?_⟩
  rwa [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
