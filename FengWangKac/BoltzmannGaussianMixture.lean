import FengWangKac.BoltzmannSubgaussian

/-! # The continuous positive density of a Gaussian convolution with an arbitrary law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

def smear (a : ℝ) (μ : Measure Velocity) (v : Velocity) := ∫ w, thermal a w v ∂μ

theorem thermal_bound (ha : 0 < a) (w v : Velocity) : ‖thermal a w v‖ ≤ thermalScale a := by
  rw [Real.norm_of_nonneg ((thermal_density ha w).pos v).le]
  exact mul_le_of_le_one_right (thermalScale_pos ha).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))

theorem continuous_thermal_pair (a : ℝ) :
    Continuous (Function.uncurry (thermal a)) := by
  unfold Function.uncurry thermal bell
  fun_prop

variable [IsProbabilityMeasure μ]

theorem thermal_input_integrable (ha : 0 < a) (v : Velocity) :
    Integrable (fun w => thermal a w v) μ :=
  Integrable.of_bound (by unfold thermal bell; fun_prop) _ (ae_of_all _ fun w =>
    thermal_bound ha w v)

theorem smear_continuous (ha : 0 < a) : Continuous (smear a μ) := by
  unfold smear
  exact continuous_of_dominated (fun v => (thermal_input_integrable (μ := μ) ha v).1)
    (fun v => ae_of_all _ fun w => thermal_bound ha w v)
    (integrable_const (thermalScale a)) (ae_of_all _ (continuous_thermal a))

theorem thermal_pair_integrable (ha : 0 < a) :
    Integrable (Function.uncurry (thermal a)) (μ.prod volume) := by
  apply (integrable_prod_iff (continuous_thermal_pair a).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun w => (thermal_density ha w).integrable),?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg ((thermal_density ha _).pos _).le,
    (thermal_density ha _).mass]
  exact integrable_const _

theorem smear_density (ha : 0 < a) (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    PositiveDensity (smear a μ) := by
  constructor
  · intro v
    apply (integral_pos_iff_support_of_nonneg (fun w => ((thermal_density ha w).pos v).le)
      (thermal_input_integrable ha v)).mpr
    simp [Function.support,((thermal_density ha _).pos v).ne']
  unfold smear
  rw [← integral_integral_swap (thermal_pair_integrable (μ := μ) ha)]
  simp [(thermal_density ha _).mass]

theorem smear_integral (ha : 0 < a) (P : UnitTest) :
    (∫ v, P.val v * smear a μ v) = ∫ v, P.val v ∂(μ ∗ thermalLaw ha) := by
  let G := fun w v => P.val v * thermal a w v
  have hi : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine (thermal_pair_integrable ha).mono
      ((P.property.1.comp measurable_snd).mul (continuous_thermal_pair a).measurable).aestronglyMeasurable ?_
    filter_upwards with z
    exact (norm_mul _ _).le.trans
      (mul_le_of_le_one_left (norm_nonneg _) (P.property.2 z.2))
  rw [integral_conv (Integrable.of_bound P.property.1.aestronglyMeasurable 1
    (ae_of_all _ P.property.2))]
  simp_rw [smear,← integral_const_mul]
  refine (integral_integral_swap hi).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (∫ v, G w v) = ∫ v, P.val (w+v) ∂((thermal_density ha 0).law : Measure Velocity)
  rw [PositiveDensity.integral_law,← integral_add_left_eq_self (G w) w]
  simp only [G,thermal,add_sub_cancel_left,sub_zero]

theorem smear_law (ha : 0 < a) :
    ((smear_density ha μ).law : Measure Velocity) = μ ∗ thermalLaw ha := by
  apply VariationBound.eq
  intro P hm hu
  rw [PositiveDensity.integral_law,smear_integral ha ⟨P,hm,hu⟩,sub_self]

end FengWangKac.Boltzmann
