import FengWangKac.BoltzmannHSLwmVariation

/-! # The distributional Fisher bound controls translations in total variation -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open Sums

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} {B : ℝ}
theorem translate_point (hc : ContDiff ℝ 1 F) (v z : Configuration n) :
    |F (v-z) - F v| ≤ ∫ s in Ioc (0:ℝ) 1, ‖z‖ * ‖fderiv ℝ F (v-s • z)‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => F (v-r • z))
      (fderiv ℝ F (v-s • z) (-z)) s := by
    have he : HasDerivAt (fun r : ℝ => v-r • z) (-z) s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_sub v
    exact ((hc.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt s he
  have hg := hc.continuous_fderiv le_rfl
  have hu : Continuous (fun r : ℝ => fderiv ℝ F (v-r • z) (-z)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hu.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,sub_zero] at hh
  rw [← hh,← Real.norm_eq_abs]
  have hi : Continuous (fun s : ℝ => ‖z‖ * ‖fderiv ℝ F (v-s • z)‖) := by fun_prop
  refine norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun s => ?_)
  rw [mul_comm,← norm_neg z]
  exact ContinuousLinearMap.le_opNorm _ _


theorem average_bound [SFinite π₀] {P : Ω → Configuration n → ℝ} {Q : Ω → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry P) (π₀.prod volume)) (hp : ∀ x v, 0 ≤ P x v)
    (he : ∀ x, Expected volume (P x) (Q x)) (hq : Expected π₀ Q B)
    (hf : ∀ v, 0 ≤ F v) (hb : ∀ v, F v ≤ ∫ x, P x v ∂π₀) :
    (∫ v, F v) ≤ B := by
  have hi : Integrable (Function.uncurry P) (π₀.prod volume) := by
    refine (integrable_prod_iff hm).mpr
      ⟨ae_of_all _ fun x => (he x).integrable,?_⟩
    refine hq.integrable.mono' hm.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Function.uncurry,Real.norm_of_nonneg (hp _ _)]
    exact (he x).le
  refine (integral_mono_of_nonneg (ae_of_all _ hf) hi.integral_prod_right
    (ae_of_all _ hb)).trans ?_
  simp only [Function.uncurry]
  rw [← integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_left hq.integrable fun x => (he x).le).trans hq.le

theorem translation_c1 (hc : ContDiff ℝ 1 F)
    (hg : Expected volume (fun v => ‖fderiv ℝ F v‖) B) (z : Configuration n) :
    (∫ v, |F (v-z)-F v|) ≤ ‖z‖ * B := by
  have hh := hc.continuous_fderiv le_rfl
  refine average_bound (π₀ := volume.restrict (Ioc (0:ℝ) 1))
    (P := fun s v => ‖z‖ * ‖fderiv ℝ F (v-s • z)‖) (Q := fun _ => ‖z‖ * B)
    (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun s => ?_)
    ⟨integrable_const _,?_⟩ (fun _ => abs_nonneg _) (fun v => translate_point hc v z)
  · refine ⟨(hg.integrable.comp_sub_right (s • z)).const_mul _,?_⟩
    rw [integral_const_mul,integral_sub_right_eq_self
      (f := fun v => ‖fderiv ℝ F v‖) (s • z)]
    exact mul_le_mul_of_nonneg_left hg.le (norm_nonneg _)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]


theorem FisherLaw.translation (hf : FisherLaw F I) (Z : Configuration n) :
    (∫ V, |F (V-Z)-F V|) ≤ ‖Z‖*(n*I) := by
  let X := fun m V => |particleMollify m F (V-Z)-particleMollify m F V|
  have hi (m : ℕ) : Integrable (X m) :=
    (((particleMollify_integrable hf.integrable m).comp_sub_right Z).sub
      (particleMollify_integrable hf.integrable m)).abs
  have ht := particleMollify_ae_tendsto hf.integrable.locallyIntegrable
  have he : ∀ᵐ V ∂volume, Tendsto (fun m => X m V) atTop (𝓝 |F (V-Z)-F V|) := by
    filter_upwards [ht,(measurePreserving_add_right volume (-Z)).quasiMeasurePreserving.ae ht]
      with V hV hZ
    simp only [X,sub_eq_add_neg]
    exact (hZ.sub hV).abs
  have hu (m) : (∫ V,X m V) ≤ ‖Z‖*(n*I) :=
    translation_c1 ((particleMollify_smooth hf.integrable.locallyIntegrable m).of_le (by simp))
      (hf.variation m) Z
  have hl : liminf (fun m => ENNReal.ofReal (∫ V,X m V)) atTop ≤
      ENNReal.ofReal (‖Z‖*(n*I)) :=
    liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal (hu m)))
  have hp (m) : 0 ≤ᵐ[volume] X m := ae_of_all _ fun _ => abs_nonneg _
  have h := (KacDiagonal.fatou_limit hi hp he (hl.trans_lt ENNReal.ofReal_lt_top)).2.trans hl
  have hI := hf.level
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
