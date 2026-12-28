import FengWangKac.LandauStageCoefficients

/-! # Power moments and compact approximations along the restricted path -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

open FiniteCeiling

namespace Run
variable (W : Run Z S)

theorem power_int (n : ℕ) (ht : 0 ≤ t) :
    Integrable (fun v => bracket v ^ n * W.u t v) := by
  obtain ⟨_,_,_,hα,hu⟩ := W.upper
  exact MomentGrowth.integrable_of_upper n (W.flow.slice _ ht)
    (W.flow.nonneg t ht) hα (hu t ht)

theorem power_limit (n : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun k => ∫ v, test n (extent k) v * W.u t v) atTop
      (𝓝 (∫ v, bracket v ^ n * W.u t v)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((test_smooth n _).continuous.mul (W.flow.slice t ht)).aestronglyMeasurable)
    (W.power_int n ht) ?_ ?_
  · intro k
    filter_upwards with v
    have he := test_range n (extent k) v
    rw [Real.norm_of_nonneg (mul_nonneg he.1 (W.flow.nonneg _ ht v))]
    exact mul_le_mul_of_nonneg_right he.2 (W.flow.nonneg _ ht v)
  · filter_upwards with v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [extent_limit.eventually (eventually_ge_atTop ‖v‖)] with k hk
    simp only [test_eq,bernsteinCutoff_one (extent_pos k) hk,one_pow,mul_one]

theorem test_continuous (n : ℕ) (R : ℝ) :
    ContinuousOn (fun s => ∫ v, test n R v * W.u s v) (Icc 0 t) := by
  obtain ⟨A,_,α,hα,hu⟩ := W.upper
  refine continuousOn_of_dominated (F := fun s v => test n R v * W.u s v)
    (fun s hs => ((test_smooth n _).continuous.mul (W.flow.slice s hs.1)).aestronglyMeasurable)
    ?_ (MomentGrowth.gaussian_power n A hα) ?_
  · intro s hs
    filter_upwards with v
    have he := test_range n R v
    rw [Real.norm_of_nonneg (mul_nonneg he.1 (W.flow.nonneg _ hs.1 v))]
    exact mul_le_mul he.2 (hu s hs.1 v) (W.flow.nonneg _ hs.1 v) (pow_pos (bracket_pos v) n).le
  · filter_upwards with v
    exact continuousOn_const.mul ((W.time_continuous v).mono Icc_subset_Ici_self)

end Run

end Stage

end Landau

end FengWangKac
