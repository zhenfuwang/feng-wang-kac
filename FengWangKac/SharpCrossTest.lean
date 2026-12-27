import FengWangKac.SharpFirstWeak
import FengWangKac.SharpSmoothMixed
import FengWangKac.FisherHardy

/-! # Dual Fisher information at one velocity -/

noncomputable section
open Real MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross

variable {X : Velocity → Velocity} {s g f : Velocity → ℝ} {I J : ℝ}

def Fisher (s : Velocity → ℝ) (I : ℝ) : Prop :=
  ∀ X : Velocity → Velocity, ContDiff ℝ 1 X → HasCompactSupport X →
    |∫ v, velocityDivergence X v * s v| ≤ I * √(∫ v, ‖X v‖^2 * s v)

theorem div_cont (hX : ContDiff ℝ 1 X) : Continuous (velocityDivergence X) := by
  refine continuous_finset_sum _ fun k _ => ?_
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  exact P.continuous.comp ((toDual ℝ Velocity).symm.continuous.comp
    ((P.contDiff.comp hX).continuous_fderiv le_rfl))

theorem div_compact (hc : HasCompactSupport X) : HasCompactSupport (velocityDivergence X) := by
  have hs (k : Fin 3) : HasCompactSupport (fun v => gradient (fun w => X w k) v k) := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) k
    have hu := hc.comp_left (g := P) (map_zero _)
    exact ((hu.fderiv ℝ).comp_left (g := (toDual ℝ Velocity).symm) (map_zero _)).comp_left
      (g := P) (map_zero _)
  unfold velocityDivergence
  simp only [Fin.sum_univ_three]
  exact ((hs 0).add (hs 1)).add (hs 2)

theorem div_int (hi : Integrable s) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun v => velocityDivergence X v * s v) :=
  hi.bdd_mul (div_cont hX).aestronglyMeasurable
    ((div_compact hc).exists_bound_of_continuous (div_cont hX))

theorem sq_int (hi : Integrable s) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (fun v => ‖X v‖^2 * s v) := by
  have hu : HasCompactSupport (fun v => ‖X v‖^2) :=
    hc.comp_left (g := fun v => ‖v‖^2) (by simp)
  have hm : Continuous (fun v => ‖X v‖^2) := hX.continuous.norm.pow _
  exact hi.bdd_mul hm.aestronglyMeasurable (hu.exists_bound_of_continuous hm)

theorem Fisher.add (hg : Fisher g I) (hf : Fisher f J) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (ig : Integrable g) (jf : Integrable f) (ng : ∀ v, 0 ≤ g v) (nf : ∀ v, 0 ≤ f v) :
    Fisher (fun v => g v + f v) (I+J) := by
  intro X hX hc
  have h₁ := integral_nonneg (μ := volume) (fun v => mul_nonneg (sq_nonneg ‖X v‖) (ng v))
  have h₂ := integral_nonneg (μ := volume) (fun v => mul_nonneg (sq_nonneg ‖X v‖) (nf v))
  simp_rw [mul_add]
  rw [integral_add (div_int ig hX hc) (div_int jf hX hc),
    integral_add (sq_int ig hX hc) (sq_int jf hX hc),add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((hg X hX hc).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right h₂)) hI))
    ((hf X hX hc).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_left h₁)) hJ)))

private theorem compact_product (hd : ContDiff ℝ 1 s) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) :
    Integrable (velocityDivergence (fun v => s v • X v)) ∧
    (∫ v, velocityDivergence (fun w => s w • X w) v) = 0 := by
  have hY : ContDiff ℝ 1 (s • X) := hd.smul hX
  have hkY : HasCompactSupport (s • X) := hc.smul_left
  have hu := integral_velocityDivergence (hY.differentiable le_rfl)
    (hY.continuous.integrable_of_hasCompactSupport hkY)
    ((hY.continuous_fderiv le_rfl).norm.integrable_of_hasCompactSupport (hkY.fderiv ℝ).norm)
  exact hu

theorem compact_ibp (hd : ContDiff ℝ 1 s) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    (∫ v, velocityDivergence X v * s v) = -(∫ v, ⟪gradient s v,X v⟫_ℝ) := by
  obtain ⟨iY,hzero⟩ := compact_product hd hX hc
  have hi := ((div_cont hX).mul hd.continuous).integrable_of_hasCompactSupport
    (μ := volume) (div_compact hc).mul_right
  have he (v : Velocity) : velocityDivergence (fun w => s w • X w) v =
      velocityDivergence X v * s v + ⟪gradient s v,X v⟫_ℝ := by
    rw [mul_comm]
    exact velocityDivergence_smul (hd.differentiable le_rfl v) (hX.differentiable le_rfl v)
  have hj : Integrable (fun v => ⟪gradient s v,X v⟫_ℝ) := by
    refine (iY.sub' hi).congr ?_
    filter_upwards with v
    rw [he,add_sub_cancel_left]
  rw [eq_neg_iff_add_eq_zero,← integral_add hi hj]
  simp_rw [← he]
  exact hzero

end FengWangKac.Sharp.Cross
