import FengWangKac.BoltzmannHSLxuDetect

/-! # Vanishing defects at almost every time for a common countable set of tests -/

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

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

theorem summable_pointwise (hi : ∀ n, Integrable (A₂ n) μ)
    (hp : ∀ n ω, 0 ≤ A₂ n ω) (hs : Summable (fun n => ∫ ω, A₂ n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => A₂ n ω) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (A₂ n ω)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have hh : (∫⁻ ω, ∑' n, ENNReal.ofReal (A₂ n ω) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [fun n => (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hh] with ω hω
  have hs' : Summable (fun n => ((A₂ n ω).toNNReal : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hω.ne
  simpa only [Real.coe_toNNReal _ (hp _ _)] using hs'.tendsto_atTop_zero

abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem Selection.vanish (h : Selection b γ f P₁ T u K L a₂) (hT : 0 ≤ T) :
    ∀ᵐ t ∂times T, ∀ i,
      Tendsto (fun n => track b γ f (a₂ n) (P₁ i) t - scalar (P₁ i).ψ (a₂ n t).f)
        atTop (𝓝 0) := by
  apply ae_all_iff.mpr
  intro i
  let d n := mismatch b γ f (a₂ n) (P₁ i)
  have hi (n : ℕ) : Integrable (d n) (times T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (mismatch_int _ _ _ (h.steps n) _ _ _)
  have hp (n : ℕ) (t : ℝ) : 0 ≤ d n t := le_min zero_le_one (abs_nonneg _)
  have hh : Summable (fun n => ∫ t, d n t ∂times T) := by
    apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [Real.norm_of_nonneg (integral_nonneg (hp n))]
    simpa only [intervalIntegral.integral_of_le hT] using h.small i n hn
  filter_upwards [summable_pointwise hi hp hh] with t ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ht.congr' ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change min (1:ℝ) |_ - _| = ‖_ - _‖
  rw [Real.norm_eq_abs]
  exact min_eq_right (le_of_lt ((min_lt_iff.mp hn).resolve_left (lt_irrefl _)))

end Transport
end FengWangKac.Boltzmann
