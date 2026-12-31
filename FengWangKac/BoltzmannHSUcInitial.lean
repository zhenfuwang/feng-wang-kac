import FengWangKac.BoltzmannHSUcMean
import FengWangKac.BoltzmannAppendixMinimum
import FengWangKac.BoltzmannAppendixDraftJet

/-! # Uniform mixed quotients at the initial time -/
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

open Decay

theorem hessian_continuity (hf : Datum f C a L) :
    UniformContinuous (fderiv ℝ (fderiv ℝ f)) := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.smooth.fderiv_right (by norm_num)
  obtain ⟨M,hM⟩ := Regularized.Transport.datum_jet hf
  apply (hc.continuous_fderiv le_rfl).uniformContinuous_of_tendsto_cocompact (x := 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (M / (ε/2)))]
    with v hv
  rw [dist_zero_right]
  exact ((hM.derivative.derivative.value v).trans
    (Regularized.tail_small hM.nonneg (half_pos hε) hv)).trans_lt (half_lt_self hε)

theorem mixed_near (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hp : p ∈ Ioc 0 δ) (hq : q ∈ Ioc 0 δ) (v : Velocity) :
    dist (v + q • η + p • ξ) v ≤ 2*δ := by
  rw [dist_eq_norm,add_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add
    ((displacement hη hq.1.le).trans hq.2)
    ((displacement hξ hp.1.le).trans hp.2)).trans_eq (two_mul δ).symm)

theorem initial (hf : Datum f C a L) : MixedCauchy f := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := (Metric.uniformContinuous_iff (f := fderiv ℝ (fderiv ℝ f))).mp (hessian_continuity hf) _ hε
  refine ⟨δ/8,by positivity,?_⟩
  intro ξ η hξ hη p hp q hq p' hp' q' hq' v
  obtain ⟨t,ht,s,hs,hd⟩ := mixed_mean hf.smooth ξ η hp.1 hq.1 v
  obtain ⟨t',ht',s',hs',hd'⟩ := mixed_mean hf.smooth ξ η hp'.1 hq'.1 v
  have he := dist_triangle (v + s • η + t • ξ) v (v + s' • η + t' • ξ)
  rw [dist_comm v] at he
  have hx := he.trans (add_le_add
    (mixed_near hξ hη ⟨ht.1,ht.2.le.trans hp.2⟩ ⟨hs.1,hs.2.le.trans hq.2⟩ v)
    (mixed_near hξ hη ⟨ht'.1,ht'.2.le.trans hp'.2⟩ ⟨hs'.1,hs'.2.le.trans hq'.2⟩ v))
  have hh := (hc (hx.trans_lt (by linarith only [hδ]))).le
  have hh' := (dist_eq_norm (fderiv ℝ (fderiv ℝ f) (v+s • η+t • ξ))
    (fderiv ℝ (fderiv ℝ f) (v+s' • η+t' • ξ))).symm.trans_le hh
  rw [hd,hd',← Real.norm_eq_abs,← ContinuousLinearMap.sub_apply,← ContinuousLinearMap.sub_apply]
  exact (unit_apply _ hη).trans ((unit_apply _ hξ).trans hh')

theorem mixed_bound (hf : Second 8 f L) (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hp : p ∈ Ioc 0 1) (hq : q ∈ Ioc 0 1) (v : Velocity) :
    |mixed ξ η p q f v| ≤ L * tail 8 v := by
  have he : mixed ξ η p q f v = inc (q • η) (inc (p • ξ) f) v / q / p := by
    unfold mixed diff inc
    rw [add_right_comm v (p • ξ) (q • η)]
    ring
  have hx := displacement hξ hp.1.le
  have hy := displacement hη hq.1.le
  have hi := hf.second (hx.trans hp.2) (hy.trans hq.2) v
  have ht := tail_pos 8 v
  have hl := hf.nonneg
  rw [he,abs_div,abs_div,abs_of_pos hp.1,abs_of_pos hq.1,div_le_iff₀ hp.1,div_le_iff₀ hq.1]
  exact hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
    hy (norm_nonneg _) (mul_nonneg (by positivity) hp.1.le))

theorem hessian_bound (hf : Second 8 f L) (hs : ContDiff ℝ 2 f) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ L * tail 8 v := by
  have hp := mul_nonneg hf.nonneg (tail_pos 8 v).le
  have hc : ContDiff ℝ 1 f := hs.of_le (by norm_num)
  have he : ContDiff ℝ 1 (fderiv ℝ f) := hs.fderiv_right (by norm_num)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
  intro ξ hξ
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
  intro η hη
  rw [Real.norm_eq_abs,← component_derivative hs]
  apply le_of_tendsto (diff_limit (he.clm_apply (contDiff_const (c := η))) ξ v).abs
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with p hp'
  rw [← diff_derivative hc]
  apply le_of_tendsto (mixed_limit hc ξ η v p).abs
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with q hq
  exact mixed_bound hf hξ.le hη.le hp' hq v

theorem upgrade_jet (hf : LogSlice f c C a A L) (hs : MixedCauchy f) :
    Jet 8 2 f (secondPrice C a L 8) := by
  have hc := hs.smooth (slice_c1 hf)
  have hu := slice_second hf 8
  have hd := (slice_first hf 8).mono (show firstPrice C a L 8 ≤ secondPrice C a L 8
    from le_max_left _ _)
  exact jet_of_two hc hu.value hd.derivative.value (hessian_bound hu hc)

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
