import FengWangKac.BoltzmannMatchingOffsets

/-! # Mixed finite differences of the product mollifier in an opposite velocity shift -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff

namespace Matching

theorem kernel_cap_pair (p q : Pair) (h : kernelPair p - kernelPair q ≠ 0) :
    1 ≤ unitCap p + unitCap q := by
  by_cases hp : kernelPair p = 0
  · have hq : kernelPair q ≠ 0 := fun he => h (by rw [hp,he,sub_zero])
    rw [cap_one hq]
    exact le_add_of_nonneg_left (cap_nonneg _)
  rw [cap_one hp]
  exact le_add_of_nonneg_right (cap_nonneg _)

theorem kernel_cap_four (p q r s : Pair) (hC : 0 ≤ C)
    (hh : |(kernelPair p - kernelPair q) - (kernelPair r - kernelPair s)| ≤ C) :
    |(kernelPair p - kernelPair q) - (kernelPair r - kernelPair s)| ≤
      C * ((unitCap p + unitCap q) + (unitCap r + unitCap s)) := by
  have hp := add_nonneg (cap_nonneg p) (cap_nonneg q)
  have hr := add_nonneg (cap_nonneg r) (cap_nonneg s)
  by_cases h : kernelPair p - kernelPair q = 0
  · by_cases h' : kernelPair r - kernelPair s = 0
    · rw [h,h',sub_zero,abs_zero]
      exact mul_nonneg hC (add_nonneg hp hr)
    exact hh.trans (le_mul_of_one_le_right hC ((kernel_cap_pair _ _ h').trans
      (le_add_of_nonneg_left hp)))
  exact hh.trans (le_mul_of_one_le_right hC ((kernel_cap_pair _ _ h).trans
    (le_add_of_nonneg_right hr)))

theorem offset_mixed (hc : TestBound kernelPair C) (h : i ≠ j)
    (v w z : Velocity) (V : Configuration n) :
    |(offset i j (v+z) V - offset i j v V) - (offset i j (w+z) V - offset i j w V)| ≤
      C*‖z‖*‖v-w‖ * ((capOn h (v+z) V + capOn h v V) +
        (capOn h (w+z) V + capOn h w V)) := by
  have hd := hc.second_difference (extract i j V+tangent v)
    (extract i j V+tangent w) (tangent z)
  rw [tangent_diff,tangent_norm,Real.norm_eq_abs,add_assoc,add_assoc,
    ← tangent_add,← tangent_add] at hd
  have hp := others_nonneg h V
  have hC := hc.nonneg
  simp only [offset_eq h,capOn,← sub_mul,← add_mul,abs_mul,abs_of_nonneg hp]
  rw [← mul_assoc _ _ (others h V)]
  exact mul_le_mul_of_nonneg_right (kernel_cap_four _ _ _ _ (by positivity) hd) hp

def kernelAverage (i j : Fin n) (Φ : Configuration n → ℝ) (v : Velocity) :=
  ∫ V, offset i j v V * Φ V

theorem average_integrable (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B)
    (i j : Fin n) (v : Velocity) :
    Integrable (fun V => offset i j v V * Φ V) := by
  simpa only [mul_comm] using (offset_integrable i j v).bdd_mul hm.aestronglyMeasurable ⟨B,hb⟩

theorem average_first (hc : TestBound kernelPair C) (h : i ≠ j)
    (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B) (v w : Velocity) :
    |kernelAverage i j Φ v - kernelAverage i j Φ w| ≤ 2*capMass*B*C*‖v-w‖ := by
  have hh := (capOn_integrable h v).add'' (capOn_integrable h w)
  rw [kernelAverage,kernelAverage,← integral_sub (average_integrable hm hb _ _ _)
    (average_integrable hm hb _ _ _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hh.const_mul (C*‖v-w‖)).mul_const B) ?_).trans_eq ?_
  · filter_upwards with V
    rw [← sub_mul,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (offset_gap hc h v w V) (hb V) (norm_nonneg _) ((abs_nonneg _).trans
      (offset_gap hc h v w V))
  rw [integral_mul_const,integral_const_mul,integral_add (capOn_integrable h v)
    (capOn_integrable h w),capOn_mass,capOn_mass]
  ring

theorem average_second (hc : TestBound kernelPair C) (h : i ≠ j)
    (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B) (v w z : Velocity) :
    |(kernelAverage i j Φ (v+z) - kernelAverage i j Φ v) -
      (kernelAverage i j Φ (w+z) - kernelAverage i j Φ w)| ≤
      4*capMass*B*C*‖z‖*‖v-w‖ := by
  have hh (v) := (capOn_integrable h (v+z)).add'' (capOn_integrable h v)
  have hi (v) := average_integrable hm hb i j v
  have hj (v) := (hi (v+z)).sub' (hi v)
  unfold kernelAverage
  rw [← integral_sub (hi _) (hi _),← integral_sub (hi _) (hi _),← integral_sub (hj _) (hj _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((((hh v).add'' (hh w)).const_mul (C*‖z‖*‖v-w‖)).mul_const B) ?_).trans_eq ?_
  · filter_upwards with V
    rw [← sub_mul,← sub_mul,← sub_mul,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (offset_mixed hc h v w z V) (hb V) (norm_nonneg _) ((abs_nonneg _).trans
      (offset_mixed hc h v w z V))
  rw [integral_mul_const,integral_const_mul,integral_add (hh v) (hh w),
    integral_add (capOn_integrable h _) (capOn_integrable h _),
    integral_add (capOn_integrable h _) (capOn_integrable h _)]
  simp only [capOn_mass]
  ring

end Matching

end FengWangKac.Boltzmann
