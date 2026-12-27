import FengWangKac.SharpLowerRadial

/-! # Absorbing the cutoff derivative in the two-label Hardy test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower
open FisherHardy First
variable {n : ℕ} {F : Configuration n → ℝ} {i j : Fin n} {ε B I : ℝ}

def hardyTest (m : ℕ) (ε : ℝ) (i j : Fin n) (V : Configuration n) :=
  weight m i V • weight m i V • radial ε i j V

theorem hardyTest_regular (m : ℕ) (he : 0 < ε) (i j : Fin n) :
    ContDiff ℝ 1 (hardyTest m ε i j) ∧ HasCompactSupport (hardyTest m ε i j) :=
  ⟨((weight_smooth m i).smul ((weight_smooth m i).smul (radial_smooth he i j))).of_le
    (by simp),(weight_compact m i).smul_right⟩

private theorem absorb {w D : ℝ} {X Y : Velocity}
    (hw : w ∈ Icc (0:ℝ) 1) (hd : ‖X‖^2 ≤ D) (hg : ‖Y‖ ≤ B) :
    ‖w • w • X‖^2 ≤ 2 * (w * (w * D + ⟪Y,X⟫_ℝ) + ⟪Y,w • X⟫_ℝ) + 4*B^2 := by
  have he : -⟪Y,X⟫_ℝ ≤ B * ‖X‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  have hh : ‖w • w • X‖ ≤ w * ‖X‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.1]
    exact mul_le_of_le_one_left (mul_nonneg hw.1 (norm_nonneg _)) hw.2
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg w),
    mul_le_mul_of_nonneg_left he hw.1,sq_nonneg (w * ‖X‖ - 2*B)]

theorem hardyTest_bound (hb : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B)
    (m : ℕ) (he : 0 < ε) (hij : i ≠ j) (V : Configuration n) :
    ‖hardyTest m ε i j V‖^2 ≤ 2 * particleDivergence (hardyTest m ε i j) i V + 4*B^2 := by
  have hw := (weight_smooth m i).differentiable (by simp) V
  have hx := (radial_smooth he i j).differentiable (by simp) V
  unfold hardyTest
  rw [particleDivergence_smul hw (hw.fun_smul hx),particleDivergence_smul hw hx]
  exact absorb (weight_range m i V) (radial_coercive he hij V) (weight_gradient hb m i V)

def hardyCost (I B : ℝ) := 4 * I^2 + 8 * B^2

theorem hardyTest_cost (hi : Integrable F) (hn : ∀ᵐ V, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (h : ParticleFisherBound F I) (hb : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B)
    (m : ℕ) (he : 0 < ε) (hij : i ≠ j) :
    Integrable (fun V => ‖hardyTest m ε i j V‖^2 * F V) ∧
    (∫ V, ‖hardyTest m ε i j V‖^2 * F V) ≤ hardyCost I B := by
  obtain ⟨hc,hk⟩ := hardyTest_regular m he i j
  let X := hardyTest m ε i j
  have hj : Integrable (fun V => ‖X V‖^2 * F V) := hi.bdd_mul
    (hc.continuous.norm.pow _).aestronglyMeasurable
    ((hk.comp_left (g := fun v => ‖v‖^2) (by simp)).exists_bound_of_continuous
      (hc.continuous.norm.pow _))
  have hd := ParticleFisher.divergence_int hi ⟨X,hc,hk⟩ i
  have hu : (∫ V, ‖X V‖^2 * F V) ≤
      ∫ V, 2 * (particleDivergence X i V * F V) + 4*B^2 * F V := by
    refine integral_mono_ae hj ((hd.const_mul 2).add (hi.const_mul _)) ?_
    filter_upwards [hn] with V hv
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hardyTest_bound hb m he hij V) hv
  rw [integral_add (hd.const_mul 2) (hi.const_mul _),integral_const_mul,integral_const_mul,hm] at hu
  have hv := (le_abs_self _).trans (h i X hc hk)
  have hz := sq_sqrt (integral_nonneg_of_ae
    (hn.mono fun V hV => mul_nonneg (sq_nonneg ‖X V‖) hV))
  refine ⟨hj,?_⟩
  change (∫ V, ‖X V‖^2 * F V) ≤ 4 * I^2 + 8 * B^2
  nlinarith only [hu,hv,hz,sq_nonneg (√(∫ V, ‖X V‖^2 * F V) - 2*I)]

end FengWangKac.Sharp.Lower
