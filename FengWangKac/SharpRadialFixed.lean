import FengWangKac.SharpRadialPivot

/-!
# Exponential moments of the radial test

The pivot is fixed first. Insertion of a label leaves an explicit
one-particle correction because the diagonal flux vanishes.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {f : Velocity → ℝ} {G H B R K c M a D L : ℝ}

theorem fixed_radial_partition (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (e : ExponentialEnergy f c M) (hs : RadialScale B K L c M a D)
    (i : Fin (N+1)) (v : Velocity) :
    let U (W : Configuration N) := radialExponent K L (radialTilt D) f R i (insertVelocity i v W)
    Integrable (fun W => exp (U W) * tensorDensity f W) ∧
      (∫ W, exp (U W) * tensorDensity f W) ≤ radialConstant B D := by
  intro U
  let X := radialTest f R v
  let d := -⟪v,smallMeanFlux f R v⟫_ℝ
  let S := insertVelocity i v ⁻¹' admissible K L i
  have hm : Measurable (insertVelocity i v) := by
    let E : Velocity × Configuration N ≃ᵐ Configuration (N+1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
    exact E.measurable.comp (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet S := hm (measurableSet_admissible K L i)
  have he : U = S.indicator (fun W => radialTilt D * (N+1:ℝ) / bracket v *
      ((N+1:ℝ)⁻¹ * ((∑ j, X (W j)) + d)) ^ 2) := by
    funext W
    simp only [U,radialExponent,S,Set.indicator,Set.mem_preimage,smallFluxTest_insertVelocity,
      insertVelocity_same,Nat.cast_add,Nat.cast_one,real_inner_smul_right,inner_add_right,
      inner_sum,inner_neg_right,X,radialTest,d]
  have hx : Measurable X :=
    (show Continuous (fun w : Velocity => ⟪v,w⟫_ℝ) from continuous_const.inner continuous_id).measurable.comp
      ((h.measurable_smallFlux_right R v).sub_const _)
  rw [he]
  refine scalar_partition hs.tilt hs.var (bracket_ge_one _) hx (radial_moment h hb e hs v)
    e.nonneg e.mass hS ?_ (by simpa only [d,abs_neg] using hb.mean v)
  intro W hw
  obtain ⟨hc,hn⟩ := (show insertVelocity i v W ∈ admissible K L i from hw)
  change energy (insertVelocity i v W) ≤ K * ((N+1 : ℕ) : ℝ) at hc
  rw [energy_insertVelocity,Nat.cast_add,Nat.cast_one] at hc
  have hl : bracket v * velocityTailSum (bracket v / 2) (insertVelocity i v W) ≤ L * (N+1:ℝ) := by
    have hneg : ¬crowded L (insertVelocity i v W) i := hn
    unfold crowded at hneg
    have hl := le_of_not_gt hneg
    simpa only [insertVelocity_same,Nat.cast_add,Nat.cast_one] using hl
  refine radial_cap h hb hs v W ((le_add_of_nonneg_left (sq_nonneg _)).trans hc) ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (bracket_pos v).le) hl
  rw [velocityTailSum,velocityTailSum, Fin.sum_univ_succAbove _ i]
  simp only [insertVelocity_same,insertVelocity_other]
  exact le_add_of_nonneg_left (velocityTailEnergy_nonneg _ _)

open private FengWangKac.conditional_partition from FengWangKac.LargeNumbersPartition in
theorem radial_partition (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (e : ExponentialEnergy f c M) (hs : RadialScale B K L c M a D)
    (i : Fin (N+1)) :
    let U := radialExponent K L (radialTilt D) f R i
    Integrable (fun V => bracket (V i)^2 * exp (U V) * tensorDensity f V) ∧
    (∫ V, bracket (V i)^2 * exp (U V) * tensorDensity f V) ≤ M/c * radialConstant B D :=
  FengWangKac.conditional_partition e i (measurable_radialExponent h e.density_integrable K L _ R i)
    (fixed_radial_partition h hb e hs i) (by unfold radialConstant; positivity)

end FengWangKac.Sharp
