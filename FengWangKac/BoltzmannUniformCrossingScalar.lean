import FengWangKac.BoltzmannUniformCrossingSlice

/-! # Uniform inversion of the peak estimate as the exponent vanishes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

theorem scalar (hU : 0 < U) (hG : 0 < G) :
    ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ p ∈ Ioc 0 d, ∀ X > (0:ℝ),
      U^(-p) ≤ X^(-p) + p*G → X ≤ M := by
  let M := U * exp (2*G)
  have hM : 0 < M := by unfold M; positivity
  have hc : Continuous (fun p : ℝ => M^(-p)) := by fun_prop (disch := positivity)
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt
    (x := 0) |>.eventually (lt_mem_nhds (show (1:ℝ)/2 < M^(-(0:ℝ)) by norm_num)))
  refine ⟨d/2,by positivity,M,hM,?_⟩
  intro p hp X hX ht
  have hv : 1/2 < M^(-p) :=
    hh (by rw [Real.dist_eq,sub_zero,abs_of_pos hp.1]; linarith only [hd,hp.2])
  have he : M^(-p) * exp (2*G*p) = U^(-p) := by
    rw [Real.rpow_def_of_pos hM,← Real.exp_add,Real.rpow_def_of_pos hU]
    unfold M
    rw [Real.log_mul hU.ne' (exp_pos _).ne',Real.log_exp]
    congr 1
    ring
  apply (Real.rpow_le_rpow_iff_of_neg hM hX (neg_neg_of_pos hp.1)).mp
  linarith only [ht,he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*G*p))
    (by positivity : 0 ≤ M^(-p)),mul_le_mul_of_nonneg_left hv.le (mul_pos hG hp.1).le]

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
