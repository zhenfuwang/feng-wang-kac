import FengWangKac.BoltzmannAppendixClassical
import FengWangKac.BoltzmannAppendixSecond
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Mixed finite differences and a uniform Cauchy criterion -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

def diff (ξ : Velocity) (p : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  (f (v + p • ξ) - f v) / p

def mixed (ξ η : Velocity) (p q : ℝ) (f : Velocity → ℝ) :=
  diff ξ p (diff η q f)

def CauchyAt (f : Velocity → ℝ) (ε δ : ℝ) : Prop :=
  ∀ ξ η : Velocity, ‖ξ‖ ≤ 1 → ‖η‖ ≤ 1 →
    ∀ p ∈ Ioc (0:ℝ) δ, ∀ q ∈ Ioc (0:ℝ) δ, ∀ p' ∈ Ioc (0:ℝ) δ, ∀ q' ∈ Ioc (0:ℝ) δ,
    ∀ v, |mixed ξ η p q f v - mixed ξ η p' q' f v| ≤ ε

def MixedCauchy (f : Velocity → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, CauchyAt f ε δ

theorem mixed_swap (ξ η : Velocity) (p q : ℝ) (f : Velocity → ℝ) :
    mixed ξ η p q f = mixed η ξ q p f := by
  funext v
  unfold mixed diff
  rw [add_right_comm v (p • ξ) (q • η)]
  ring

theorem diff_c1 (hc : ContDiff ℝ 1 f) (ξ : Velocity) (p : ℝ) : ContDiff ℝ 1 (diff ξ p f) :=
  ((hc.comp (contDiff_id.add contDiff_const)).sub hc).div_const _

theorem diff_limit (hc : ContDiff ℝ 1 f) (ξ v : Velocity) :
    Tendsto (fun p => diff ξ p f v) (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ f v ξ)) := by
  have ht : HasDerivAt (fun p : ℝ => v + p • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const ξ).const_add v
  have h := (hc.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 ht
  have h' := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) from nhdsWithin_mono _ (fun _ hp => ne_of_gt hp))
  simpa only [Function.comp_apply,zero_smul,add_zero,zero_add,smul_eq_mul,diff,div_eq_inv_mul] using h'

theorem mixed_limit (hc : ContDiff ℝ 1 f) (ξ η v : Velocity) (p : ℝ) :
    Tendsto (fun q => mixed ξ η p q f v) (𝓝[>] (0:ℝ))
      (𝓝 (fderiv ℝ (diff ξ p f) v η)) := by
  simp_rw [mixed_swap ξ η]
  exact diff_limit (diff_c1 hc ξ p) η v

theorem CauchyAt.derivative (h : CauchyAt f ε δ) (hc : ContDiff ℝ 1 f)
    (hε : 0 ≤ ε) (hξ : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc 0 δ) (hp' : p' ∈ Ioc 0 δ) (v : Velocity) :
    dist (fderiv ℝ (diff ξ p f) v) (fderiv ℝ (diff ξ p' f) v) ≤ ε := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε
  intro η hη
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  apply le_of_tendsto ((mixed_limit hc ξ η v p).sub (mixed_limit hc ξ η v p')).abs
  filter_upwards [Ioc_mem_nhdsGT (hp.1.trans_le hp.2)] with q hq
  exact h ξ η hξ hη.le p hp q hq p' hp' q hq v

theorem MixedCauchy.derivative (h : MixedCauchy f) (hc : ContDiff ℝ 1 f) (hξ : ‖ξ‖ ≤ 1) :
    ∃ G, TendstoUniformly (fun p => fderiv ℝ (diff ξ p f)) G (𝓝[>] (0:ℝ)) := by
  have he (v : Velocity) : Cauchy (Filter.map (fun p => fderiv ℝ (diff ξ p f) v) (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hd⟩ := h _ (half_pos hε)
    refine ⟨_,image_mem_map (Ioc_mem_nhdsGT hδ),?_⟩
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (hd.derivative hc (half_pos hε).le hξ hp hq v).trans_lt (half_lt_self hε)
  choose G hG using fun v => cauchy_iff_exists_le_nhds.mp (he v)
  refine ⟨G,Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)⟩
  obtain ⟨δ,hδ,hd⟩ := h _ (half_pos hε)
  filter_upwards [Ioc_mem_nhdsGT hδ] with p hp v
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have hu : Tendsto (fun q => fderiv ℝ (diff ξ q f) v) (𝓝[>] 0) (𝓝 (G v)) := hG v
  apply le_of_tendsto (hu.dist tendsto_const_nhds)
  filter_upwards [Ioc_mem_nhdsGT hδ] with q hq
  exact hd.derivative hc (half_pos hε).le hξ hq hp v

theorem MixedCauchy.component (h : MixedCauchy f) (hc : ContDiff ℝ 1 f) (hξ : ‖ξ‖ ≤ 1) :
    ContDiff ℝ 1 (fun v => fderiv ℝ f v ξ) := by
  obtain ⟨G,hG⟩ := h.derivative hc hξ
  have hh (v : Velocity) : HasFDerivAt (fun x => fderiv ℝ f x ξ) (G v) v :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun p x => ((diff_c1 hc ξ p).differentiable le_rfl x).hasFDerivAt)
      (diff_limit hc ξ) v
  refine contDiff_one_iff_fderiv.mpr ⟨fun v => (hh v).differentiableAt,?_⟩
  rw [funext fun v => (hh v).fderiv]
  exact hG.continuous (Eventually.of_forall fun p =>
    (contDiff_one_iff_fderiv.mp (diff_c1 hc ξ p)).2)

theorem MixedCauchy.smooth (h : MixedCauchy f) (hc : ContDiff ℝ 1 f) :
    ContDiff ℝ 2 f := by
  refine (contDiff_succ_iff_fderiv (n := 1)).mpr
    ⟨hc.differentiable le_rfl,by simp,?_⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let π' := fun i : Fin 3 => (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ)
  have he : fderiv ℝ f = fun v => ∑ i, (fderiv ℝ f v (e i)) • π' i := by
    ext v y
    conv_lhs => rw [← e.sum_repr y,map_sum]
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  rw [he]
  exact ContDiff.sum fun i _ =>
    (h.component hc (e.norm_eq_one i).le).smul contDiff_const

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
