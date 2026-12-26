import FengWangKac.SharpWeightedAverage
import FengWangKac.SharpRadialFixed
import FengWangKac.SharpDual

/-!
# Dual square on labels with controlled velocity tails

For a configuration of energy at most K N, the ordinary vector and
radial exponential tests control the two summands of the dual norm.
The resulting constant is independent of the velocity truncation.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {f : Velocity → ℝ} {G H B R K c M a D L b r : ℝ}

def vectorExponent (K b : ℝ) (f : Velocity → ℝ) (R : ℝ) (i : Fin N) :=
  singleTestExponent K b (smallFluxTest f R) i

def dualControl (K L b r : ℝ) (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) :=
  K/b * energyAverage (vectorExponent K b f R) V +
    K/r * energyAverage (radialExponent K L r f R) V

theorem vector_conditional (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (s : SquareScale (centeredFluxBound G H c M) c M K a D) (R : ℝ) (N : ℕ) :
    ConditionalBound (tensorDensity (N := N) f)
      (vectorExponent K (squareTilt D) f R)
      (M/c * fixedPartitionBound (centeredFluxBound G H c M) D) := by
  refine ⟨fun i => ?_,fun i V => ?_,fun i => h.single_smallFlux_partition e s R i⟩
  · exact (measurable_const.mul ((h.measurable_smallFluxTest
      e.density_integrable R i).norm.pow_const 2)).indicator measurableSet_lowEnergy
  · unfold vectorExponent singleTestExponent
    refine Set.indicator_nonneg (fun W _ => ?_) V
    unfold squareTilt
    positivity

theorem radial_conditional (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (e : ExponentialEnergy f c M) (s : RadialScale B K L c M a D) (N : ℕ) :
    ConditionalBound (tensorDensity (N := N) f)
      (radialExponent K L (radialTilt D) f R) (M/c * radialConstant B D) := by
  refine ⟨measurable_radialExponent h e.density_integrable K L _ R,fun i V => ?_,?_⟩
  · exact Set.indicator_nonneg (fun W _ => by
      have := bracket_pos (W i)
      unfold radialTilt
      positivity) V
  · cases N with
    | zero => exact fun i => Fin.elim0 i
    | succ n => exact radial_partition h hb e s

theorem controlled_labels (hN : 0 < N) (hK : 0 < K) (hb : 0 < b) (hr : 0 < r)
    (f : Velocity → ℝ) (R L : ℝ) {V : Configuration N} (he : V ∈ lowEnergy K N) :
    (∑ i, if crowded L V i then 0 else dualSq (V i) (smallFluxTest f R V i)) ≤
      dualControl K L b r f R V := by
  have hn : (0:ℝ) < N := by positivity
  have hv := hn.trans_le (energy_ge_count V)
  have hm : 1 ≤ K * N / energy V := (one_le_div hv).mpr he
  simp only [dualControl,energyAverage,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hx := bracket_pos (V i)
  rw [vectorExponent,singleTestExponent,Set.indicator_of_mem he,radialExponent]
  split_ifs with hc
  · rw [Set.indicator_of_notMem (show V ∉ admissible K L i from fun hw => hw.2 hc)]
    positivity
  rw [Set.indicator_of_mem (show V ∈ admissible K L i from ⟨he,hc⟩),dualSq]
  have hxx := bracket_ge_one (V i)
  let z := smallFluxTest f R V i
  let x := bracket (V i)
  have hq : 0 ≤ x^2 * ‖z‖^2 + x * ⟪V i,z⟫_ℝ^2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hx.le (sq_nonneg _))
  calc
    _ ≤ x^2 * ‖z‖^2 + x * ⟪V i,z⟫_ℝ^2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hxx (by decide : 2 ≠ 0)) (sq_nonneg _)) le_rfl
    _ ≤ (K*N/energy V) * (x^2 * ‖z‖^2 + x * ⟪V i,z⟫_ℝ^2) :=
      le_mul_of_one_le_left hq hm
    _ = _ := by unfold x z; field_simp

end FengWangKac.Sharp
