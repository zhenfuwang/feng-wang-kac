import FengWangKac.BoltzmannAppendixKato
import FengWangKac.KacResolventConvexAbs

/-! # The sign test selected by smooth convex approximations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open KacResolventConvex

def signum (x : ℝ) := x / |x|

theorem signum_measurable : Measurable signum :=
  measurable_id.div measurable_id.abs

theorem signum_bound (x : ℝ) : ‖signum x‖ ≤ 1 := by
  rw [signum,Real.norm_eq_abs,abs_div,abs_abs]
  by_cases h : x = 0
  · simp [h]
  rw [div_self (abs_ne_zero.mpr h)]

theorem signum_mul (x : ℝ) : signum x * x = |x| := by
  by_cases h : x = 0
  · simp [h]
  rw [signum,div_mul_eq_mul_div,div_eq_iff (abs_ne_zero.mpr h),← sq,← sq,sq_abs]

theorem sign_test (hm : Measurable f) : SignTest f (fun v => signum (f v)) :=
  ⟨signum_measurable.comp hm,fun _ => signum_bound _,fun _ => signum_mul _⟩

def slopeAbs (n : ℕ) := deriv (approxAbs (1/((n:ℝ)+1)))

theorem slopeAbs_continuous (n : ℕ) : Continuous (slopeAbs n) :=
  (smooth (show 0 < 1/((n:ℝ)+1) by positivity)).continuous_deriv (by simp)

theorem slopeAbs_bound (n : ℕ) (x : ℝ) : ‖slopeAbs n x‖ ≤ 1 := by
  have hp : 0 < 1/((n:ℝ)+1) := by positivity
  rw [slopeAbs,first hp,Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _),
    div_le_iff₀ (by positivity),one_mul,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem slopeAbs_tendsto (x : ℝ) : Tendsto (fun n => slopeAbs n x) atTop (𝓝 (signum x)) := by
  simp_rw [slopeAbs,fun n : ℕ => first (show 0 < 1/((n:ℝ)+1) by positivity) x]
  by_cases h : x = 0
  · simp [h,signum]
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto (fun n : ℕ => √(x^2+(1/((n:ℝ)+1))^2)) atTop (𝓝 |x|) := by
    rw [← Real.sqrt_sq_eq_abs]
    simpa using ((tendsto_const_nhds (x := x^2)).add (ht.pow 2)).sqrt
  exact tendsto_const_nhds.div hh (abs_ne_zero.mpr h)

end Appendix

end FengWangKac.Boltzmann
