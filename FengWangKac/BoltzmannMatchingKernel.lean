import FengWangKac.BoltzmannMatchingDeficit
import FengWangKac.BoltzmannDifferenceTest
import FengWangKac.SmoothProfileKernel

/-! # First and mixed second differences of the compact two-particle smoothing kernel -/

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

theorem TestBound.first_difference {G : E → ℝ} (h : TestBound G C) (x y : E) :
    ‖G x-G y‖ ≤ C*‖x-y‖ :=
  (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by norm_num) z) (fun z _ => h.first z)
    (mem_univ y) (mem_univ x)

theorem TestBound.second_difference {G : E → ℝ} (h : TestBound G C) (x y z : E) :
    ‖(G (x+z)-G x) - (G (y+z)-G y)‖ ≤ C*‖z‖*‖x-y‖ := by
  have hd := derivative_of_shift (h.smooth.differentiable (by norm_num))
  have hu := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  refine (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun w => G (w+z)-G w) (fun w _ => (hd w z).differentiableAt) ?_
    (mem_univ y) (mem_univ x)
  intro w _
  rw [(hd w z).fderiv]
  simpa only [add_sub_cancel_left] using
    (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hu w) (fun w _ => h.second w) (mem_univ w) (mem_univ (w+z))

namespace Matching

def kernelPair := product SmoothProfile.kernel SmoothProfile.kernel

def unitCap : Pair → ℝ := (Metric.closedBall (0 : Pair) 1).indicator (fun _ => 1)

def capMass := ∫ p, unitCap p

theorem cap_integrable : Integrable unitCap :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall (0 : Pair) 1).measure_ne_top)

theorem cap_nonneg (p : Pair) : 0 ≤ unitCap p :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem capMass_nonneg : 0 ≤ capMass := integral_nonneg cap_nonneg

theorem kernel_support (hp : kernelPair p ≠ 0) : p ∈ Metric.closedBall (0 : Pair) 1 := by
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right,Prod.norm_def]
  have he := mul_ne_zero_iff.mp hp
  exact max_le (SmoothProfile.support _ (subset_tsupport _ he.1))
    (SmoothProfile.support _ (subset_tsupport _ he.2))

theorem cap_one (hp : kernelPair p ≠ 0) : unitCap p = 1 :=
  Set.indicator_of_mem (kernel_support hp) _

theorem kernel_test : ∃ C, TestBound kernelPair C := by
  have h : ContDiff ℝ 2 SmoothProfile.kernel :=
    SmoothProfile.smooth.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  refine test_bound ((h.comp contDiff_fst).mul (h.comp contDiff_snd))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pair) 1) ?_)
  exact fun _ hp => kernel_support hp

def tangent (v : Velocity) : Pair := (v,-v)

theorem tangent_norm (v : Velocity) : ‖tangent v‖ = ‖v‖ := by
  simp [tangent,Prod.norm_def]

theorem tangent_add (v w : Velocity) : tangent (v+w) = tangent v + tangent w := by
  exact Prod.ext rfl (by simp [tangent,add_comm])

theorem tangent_diff (p : Pair) (v w : Velocity) :
    ‖(p+tangent v) - (p+tangent w)‖ = ‖v-w‖ := by
  rw [add_sub_add_left_eq_sub,← tangent_norm (v-w)]
  congr 1
  exact Prod.ext rfl (by simp [tangent,sub_eq_add_neg,add_comm])

end Matching

end FengWangKac.Boltzmann
