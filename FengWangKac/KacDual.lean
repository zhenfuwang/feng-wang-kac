import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real L¹ duality on a finite measure space

We restrict a bounded functional to L² and use the Riesz representation
there. Indicators identify the essential bound of the representative.
The density of simple functions then extends the representation to all
of L¹. This applies to finite weighted particle laws without any
topological assumptions on the underlying measurable space.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace FengWangKac.KacDual

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}

private theorem integrable_pair (hu : AEStronglyMeasurable u μ)
    (hb : ∀ᵐ x ∂μ, |u x| ≤ 1) (g : Lp ℝ 1 μ) : Integrable (fun x => g x * u x) μ := by
  refine (L1.integrable_coeFn g).norm.mono' ((Lp.aestronglyMeasurable g).mul hu) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, Real.norm_eq_abs (u x)]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

private def pairingLinear (hu : AEStronglyMeasurable u μ)
    (hb : ∀ᵐ x ∂μ, |u x| ≤ 1) : Lp ℝ 1 μ →ₗ[ℝ] ℝ where
  toFun g := ∫ x, g x * u x ∂μ
  map_add' g h := by
    rw [← integral_add (integrable_pair hu hb g) (integrable_pair hu hb h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g h] with x hx
    rw [hx, Pi.add_apply, add_mul]
  map_smul' c g := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A bounded measurable multiplier acts on L¹ by integration. -/
def pairing (hu : AEStronglyMeasurable u μ) (hb : ∀ᵐ x ∂μ, |u x| ≤ 1) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  (pairingLinear hu hb).mkContinuous 1 fun g => by
    rw [one_mul, L1.norm_eq_integral_norm]
    refine norm_integral_le_of_norm_le (L1.integrable_coeFn g).norm ?_
    filter_upwards [hb] with x hx
    rw [norm_mul, Real.norm_eq_abs (u x)]
    exact mul_le_of_le_one_right (norm_nonneg _) hx

theorem pairing_norm_le (hu : AEStronglyMeasurable u μ) (hb : ∀ᵐ x ∂μ, |u x| ≤ 1) :
    ‖pairing hu hb‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem pairing_toL1 (hu : AEStronglyMeasurable u μ) (hb : ∀ᵐ x ∂μ, |u x| ≤ 1)
    {g : α → ℝ} (hg : Integrable g μ) :
    pairing hu hb (hg.toL1 g) = ∫ x, g x * u x ∂μ := by
  change (∫ x, hg.toL1 g x * u x ∂μ) = _
  exact integral_congr_ae (hg.coeFn_toL1.mul Filter.EventuallyEq.rfl)

variable (μ) [IsFiniteMeasure μ]

private def inclusionLinear : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun g := ⟨g.val, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) g.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of L² in L¹, with the original representative. -/
def inclusion : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (inclusionLinear μ).mkContinuous (μ Set.univ ^ (1 / 2 : ℝ)).toReal fun g => by
    have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.aestronglyMeasurable g)
    rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at he
    change (eLpNorm g 1 μ).toReal ≤ _
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))) he).trans_eq ?_
    rw [ENNReal.toReal_mul, mul_comm, Lp.norm_def]

variable {μ}

/-- Two L¹ functionals agreeing on the embedded L² space agree everywhere. -/
theorem ext_of_inclusion {ℓ T : Lp ℝ 1 μ →L[ℝ] ℝ}
    (h : ∀ g : Lp ℝ 2 μ, ℓ (inclusion μ g) = T (inclusion μ g)) :
    ℓ = T := by
  apply ContinuousLinearMap.ext
  refine Lp.induction ENNReal.one_ne_top (fun g : Lp ℝ 1 μ => ℓ g = T g) ?_ ?_
    (isClosed_eq ℓ.continuous T.continuous)
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact h (indicatorConstLp 2 hs hμs.ne c)
  · intro f g hf hg _ h₁ h₂
    rw [map_add, map_add, h₁, h₂]

private theorem indicator_bound (ℓ : Lp ℝ 1 μ →L[ℝ] ℝ) (h : ‖ℓ‖ ≤ 1)
    (y : Lp ℝ 2 μ) (hy : ∀ g : Lp ℝ 2 μ, ℓ (inclusion μ g) = ∫ x, g x * y x ∂μ)
    (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
    |∫ x in s, y x ∂μ| ≤ μ.real s := by
  let g := indicatorConstLp 2 hs hμs.ne (1 : ℝ)
  have he : ℓ (inclusion μ g) = ∫ x in s, y x ∂μ := by
    rw [hy, ← integral_indicator hs]
    apply integral_congr_ae
    have hg : (fun x => g x) =ᵐ[μ] s.indicator (fun _ => 1) := indicatorConstLp_coeFn
    filter_upwards [hg] with x hx
    by_cases hxs : x ∈ s <;> simp [hx, hxs]
  rw [← he, ← Real.norm_eq_abs]
  refine (ℓ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans_eq ?_)
  change ‖indicatorConstLp 1 hs hμs.ne (1 : ℝ)‖ = _
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp

/-- Every functional in the closed unit ball of the dual of L¹ has a
representative bounded almost everywhere by one. -/
theorem represent (ℓ : Lp ℝ 1 μ →L[ℝ] ℝ) (h : ‖ℓ‖ ≤ 1) :
    ∃ u : α → ℝ, AEStronglyMeasurable u μ ∧ (∀ᵐ x ∂μ, |u x| ≤ 1) ∧
      ∀ (g : α → ℝ) (hg : Integrable g μ), ℓ (hg.toL1 g) = ∫ x, g x * u x ∂μ := by
  let y := (toDual ℝ (Lp ℝ 2 μ)).symm (ℓ.comp (inclusion μ))
  have hy (g : Lp ℝ 2 μ) : ℓ (inclusion μ g) = ∫ x, g x * y x ∂μ := by
    have he : ⟪y,g⟫_ℝ = ℓ (inclusion μ g) := toDual_symm_apply
    rw [← he, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  have hi := (Lp.memLp y).integrable (by norm_num)
  have hb := indicator_bound ℓ h y hy
  have h₁ : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] y := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hi fun s hs hμs => ?_
    simpa [setIntegral_const] using (abs_le.mp (hb s hs hμs)).1
  have h₂ : (fun x => y x) ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const _) fun s hs hμs => ?_
    simpa [setIntegral_const] using (abs_le.mp (hb s hs hμs)).2
  have hu : ∀ᵐ x ∂μ, |y x| ≤ 1 := by
    filter_upwards [h₁,h₂] with x hx hx'
    exact abs_le.mpr ⟨hx,hx'⟩
  have ht : ℓ = pairing (Lp.aestronglyMeasurable y) hu :=
    ext_of_inclusion fun g => hy g
  refine ⟨y,Lp.aestronglyMeasurable y,hu,fun g hg => ?_⟩
  rw [ht, pairing_toL1]

end FengWangKac.KacDual
