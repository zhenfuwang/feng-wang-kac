import FengWangKac.BoltzmannHSLxrDynamics

/-! # Positive combinations commute with expectations and collision drifts -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

def combination (P : Fin k → Observable) (c : Fin k → ℝ) (v : Velocity) :=
  ∑ i, c i * (P i).ψ v

theorem regular_combination (P : Fin k → Observable) (hc : ∀ i, 0 ≤ c₀ i) :
    SmoothProbe (combination P c₀) (∑ i, c₀ i * (P i).K) (∑ i, c₀ i * (P i).M) := by
  have hs : ContDiff ℝ 2 (combination P c₀) :=
    ContDiff.sum fun i _ => contDiff_const.mul (P i).regular.regular
  have hk (i : Fin k) := (P i).regular.nonneg
  refine ⟨⟨hs.continuous.measurable,Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hk i),
    fun v w => ?_⟩,hs,fun v => ?_⟩
  · rw [combination,combination,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (hc i),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((P i).regular.bound _ _) (hc i)
  exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) ((P i).regular.range _).1),
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((P i).regular.range _).2 (hc i)⟩

theorem scalar_combination (P : Fin k → Observable) (c : Fin k → ℝ) (hf : Density f) :
    scalar (combination P c) f = sumTest c (sample P f) := by
  simp only [scalar,combination,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => ((P i).int hf).const_mul _)]
  simp only [integral_const_mul,sample,sumTest,scalar]

theorem flow_combination (P : Fin k → Observable) (c : Fin k → ℝ)
    (W : Dynamics b γ) (hf : Density f) (hi : FisherBound f I) :
    flow (full b γ) f (combination P c) = sumTest c (push b γ P f) := by
  have hh (i : Fin k) := (P i).regular.toProbe.integrable hf W.soft
    (inverse_rough hf hi) (sq_nonneg _) W.moment
  have hu (e : Event) : Comparison.motion f (combination P c) e =
      ∑ i, c i * Comparison.motion f (P i).ψ e := by
    simp only [Comparison.motion,impact,combination,← Finset.sum_sub_distrib,
      Finset.sum_mul,← mul_sub,mul_assoc]
  change (∫ e, Comparison.motion f (combination P c) e ∂(full b γ).law) = _
  simp_rw [hu]
  rw [integral_finset_sum _ (fun i _ => (hh i).const_mul _)]
  simp only [integral_const_mul,sumTest,push,Comparison.motion,flow]

end Transport
end FengWangKac.Boltzmann
