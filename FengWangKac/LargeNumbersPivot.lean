import FengWangKac.LargeNumbersFlux

/-!
# Conditioning on one particle in the partition function

We insert an arbitrary fixed velocity at index i. The conditional estimate
is uniform in this velocity and the number of remaining particles.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {G H B R K c M a D : ℝ}

/-- A common interval and scale for the centered flux moments. -/
structure SquareScale (B c M K a D : ℝ) : Prop where
  interval_pos : 0 < a
  scale_pos : 0 < D
  interval_le : 3 * a * B ≤ c
  variance_le : 2 * M / a ^ 2 ≤ D ^ 2
  cap_le : B * K ≤ 4 * a * D ^ 2

theorem exists_squareScale (hB : 0 < B) (hc : 0 < c) (hM : 0 < M) (hK : 0 < K) :
    ∃ a D, SquareScale B c M K a D := by
  let a := c / (3 * B)
  have ha : 0 < a := by unfold a; positivity
  let d := 2 * M / a ^ 2 + B * K / (4 * a)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨a, √d, ha, sqrt_pos.mpr hd, ?_, ?_, ?_⟩
  · unfold a
    field_simp
    exact le_rfl
  · rw [sq_sqrt hd.le]
    exact le_add_of_nonneg_right (by positivity)
  · rw [sq_sqrt hd.le, mul_comm (4 * a), ← div_le_iff₀ (by positivity : 0 < 4 * a)]
    exact le_add_of_nonneg_left (by positivity)

/-- Insert the fixed particle, leaving all remaining indices in order. -/
def insertVelocity (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) :
    Configuration (N + 1) := i.insertNth (α := fun _ => Velocity) v W

theorem insertVelocity_same (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) :
    insertVelocity i v W i = v := Fin.insertNth_apply_same _ _ _

theorem insertVelocity_other (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) (j : Fin N) :
    insertVelocity i v W (i.succAbove j) = W j := Fin.insertNth_apply_succAbove _ _ _ _

theorem energy_insertVelocity (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) :
    energy (insertVelocity i v W) = bracket v ^ 2 + energy W := by
  rw [energy, Fin.sum_univ_succAbove _ i]
  simp only [insertVelocity_same, insertVelocity_other, energy]

theorem tensorDensity_insertVelocity (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) :
    tensorDensity f (insertVelocity i v W) = f v * tensorDensity f W := by
  rw [tensorDensity, Fin.prod_univ_succAbove _ i]
  simp only [insertVelocity_same, insertVelocity_other, tensorDensity]

theorem smallFluxTest_insertVelocity (i : Fin (N + 1)) (v : Velocity) (W : Configuration N) :
    smallFluxTest f R (insertVelocity i v W) i =
      (N + 1 : ℝ)⁻¹ • ((∑ j, centeredSmallFlux f R v (W j)) + -smallMeanFlux f R v) := by
  rw [smallFluxTest, defectTest, Fin.sum_univ_succAbove _ i]
  have hdiag : smallFlux f R v v = 0 := by simp [smallFlux]
  simp only [insertVelocity_same, insertVelocity_other, hdiag, zero_add,
    centeredSmallFlux, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  have hx (x y : Velocity) : x - (N : ℝ) • y + -y = x - (N + 1 : ℝ) • y := by module
  rw [hx, smul_sub, inv_smul_smul₀ (by positivity : (N + 1 : ℝ) ≠ 0)]

/-- Uniform partition function estimate with particle i fixed at velocity v. -/
theorem FluxBounds.fixed_smallFlux_partition (h : FluxBounds f G H)
    (e : ExponentialEnergy f c M)
    (s : SquareScale (centeredFluxBound G H c M) c M K a D)
    (R : ℝ) (i : Fin (N + 1)) (v : Velocity) :
    let U (W : Configuration N) :=
      singleTestExponent K (squareTilt D) (smallFluxTest f R) i (insertVelocity i v W)
    Integrable (fun W => exp (U W) * tensorDensity f W) ∧
      (∫ W, exp (U W) * tensorDensity f W) ≤ fixedPartitionBound (centeredFluxBound G H c M) D := by
  intro U
  let X := centeredSmallFlux f R v
  let d := -smallMeanFlux f R v
  let S := {W : Configuration N | bracket v ^ 2 + energy W ≤ K * (N + 1 : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.add continuous_energy.measurable) measurable_const
  have hcap (W) (hw : W ∈ S) : energy W ≤ K * (N + 1 : ℝ) :=
    (le_add_of_nonneg_left (sq_nonneg (bracket v))).trans hw
  have heq : U = S.indicator (fun W => squareTilt D * (N + 1 : ℝ) *
      ‖(N + 1 : ℝ)⁻¹ • ((∑ j, X (W j)) + d)‖ ^ 2) := by
    funext W
    have he : insertVelocity i v W ∈ lowEnergy K (N + 1) ↔ W ∈ S := by
      simp only [S, lowEnergy, Set.mem_setOf_eq, energy_insertVelocity, Nat.cast_add, Nat.cast_one]
    simp only [U, singleTestExponent, Set.indicator, he, smallFluxTest_insertVelocity,
      Nat.cast_add, Nat.cast_one, X, d]
  have hx := h.measurable_smallFlux_right R v
  have hX : Measurable X := hx.sub_const (smallMeanFlux f R v)
  obtain ⟨hd, hb⟩ := h.centeredSmallFlux_bounds e R v
  have hB := (h.centeredFluxBound_pos e).le
  rw [heq]
  refine fixed_velocity_partition s.interval_pos s.scale_pos hB s.cap_le hX hb ?_
    e.nonneg e.mass hS hcap (by rwa [show d = _ from rfl, norm_neg])
  intro k
  have hm : Measurable (fun w => X w k) := (PiLp.continuous_apply 2 _ k).measurable.comp hX
  refine localMomentBound_of_centered s.interval_pos hB hm ?_ s.interval_le s.variance_le
    e.nonneg e.mass (h.centeredSmallFlux_mean_zero e R v k) e.integrable e.bound
  intro w
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (X w) k).trans (hb w)

end FengWangKac
