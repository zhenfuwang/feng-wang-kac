import FengWangKac.BoltzmannHSUcUniform

/-! # Continuity of the Hessian under a common mixed quotient modulus -/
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
variable {seq : ℕ → Velocity → ℝ} {S : Set (Velocity → ℝ)}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}

theorem CauchyAt.hessian (h : CauchyAt f ε δ) (hc : ContDiff ℝ 2 f)
    (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hp : p ∈ Ioc 0 δ) (hq : q ∈ Ioc 0 δ) (v : Velocity) :
    |mixed ξ η p q f v - fderiv ℝ (fderiv ℝ f) v ξ η| ≤ ε := by
  have hd := hp.1.trans_le hp.2
  have hs : ContDiff ℝ 1 f := hc.of_le (by norm_num)
  have he : ContDiff ℝ 1 (fderiv ℝ f) := hc.fderiv_right (by norm_num)
  rw [← component_derivative hc]
  apply le_of_tendsto (tendsto_const_nhds.sub
    (diff_limit (he.clm_apply (contDiff_const (c := η))) ξ v)).abs
  filter_upwards [Ioc_mem_nhdsGT hd] with p' hp'
  rw [← diff_derivative hs]
  apply le_of_tendsto (tendsto_const_nhds.sub (mixed_limit hs ξ η v p')).abs
  filter_upwards [Ioc_mem_nhdsGT hd] with q' hq'
  exact h ξ η hξ hη p hp q hq p' hp' q' hq' v

theorem mixed_tendsto (h : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (ξ η : Velocity) (p q : ℝ) (v : Velocity) :
    Tendsto (fun n => mixed ξ η p q (seq n) v) atTop (𝓝 (mixed ξ η p q f v)) :=
  ((((h _).sub (h _)).div_const q).sub (((h _).sub (h _)).div_const q)).div_const p

theorem UniformMixed.limit (hS : UniformMixed S) (hs : ∀ n, seq n ∈ S)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    MixedCauchy f := by
  intro ε hε
  obtain ⟨δ,hd,hi⟩ := hS _ hε
  refine ⟨δ,hd.1,?_⟩
  intro ξ η hξ hη p hp q hq p' hp' q' hq' v
  apply le_of_tendsto ((mixed_tendsto ht ξ η p q v).sub (mixed_tendsto ht ξ η p' q' v)).abs
  exact Eventually.of_forall fun n =>
    hi _ (hs n) ξ η hξ hη p hp q hq p' hp' q' hq' v

theorem UniformMixed.cluster (hS : UniformMixed S) (hs : ∀ n, seq n ∈ S)
    (hc : ∀ n, ContDiff ℝ 2 (seq n)) (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (hP : Tendsto (fun n => fderiv ℝ (fderiv ℝ (seq n)) v) atTop (𝓝 P)) :
    P = fderiv ℝ (fderiv ℝ f) v := by
  have hε (ε : ℝ) (h : 0 < ε) : ‖P - fderiv ℝ (fderiv ℝ f) v‖ ≤ ε := by
    obtain ⟨δ,hd,hi⟩ := hS _ (half_pos h)
    obtain ⟨r,hr,hh⟩ := hS.limit hs ht _ (half_pos h)
    let d := min δ r
    have hm : d ∈ Ioc 0 δ := ⟨lt_min hd.1 hr,min_le_left _ _⟩
    have hm' : d ∈ Ioc 0 r := ⟨hm.1,min_le_right _ _⟩
    apply ContinuousLinearMap.opNorm_le_of_unit_norm h.le
    intro ξ hξ
    apply ContinuousLinearMap.opNorm_le_of_unit_norm h.le
    intro η hη
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
    have h₁ : |mixed ξ η d d f v - P ξ η| ≤ ε/2 := by
      have hv : Continuous (fun Q : Velocity →L[ℝ] Velocity →L[ℝ] ℝ => Q ξ η) :=
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      apply le_of_tendsto ((mixed_tendsto ht ξ η d d v).sub ((hv.tendsto _).comp hP)).abs
      exact Eventually.of_forall fun n =>
        (hi _ (hs n)).hessian (hc n) hξ.le hη.le hm hm _
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ (mixed ξ η d d f v) _).trans
      ((add_le_add h₁ (hh.hessian hf hξ.le hη.le hm' hm' v)).trans_eq (add_halves _))
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε' =>
    by simpa using hε ε hε') (norm_nonneg (P - fderiv ℝ (fderiv ℝ f) v)))

theorem UniformMixed.hessian (hS : UniformMixed S) (hs : ∀ n, seq n ∈ S)
    (hi : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (seq n)) v) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) v)) := by
  have hc (n) := (hS.member (hs n)).smooth (slice_c1 (hi n))
  have hf := (hS.limit hs ht).smooth (slice_c1 (slice_limit hi ht))
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  letI : ProperSpace (Velocity →L[ℝ] Velocity →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (Velocity →L[ℝ] Velocity →L[ℝ] ℝ)
  let X := fun n => fderiv ℝ (fderiv ℝ (seq (φ n))) v
  have hx (n : ℕ) : X n ∈ closedBall 0 (secondPrice C a L 8 * tail 8 v) := by
    rw [mem_closedBall,dist_zero_right (X n)]
    exact hessian_bound (slice_second (hi (φ n)) 8) (hc (φ n)) v
  obtain ⟨P,_,ι,hι,hP⟩ := (isCompact_closedBall _ _).tendsto_subseq hx
  have he := hS.cluster (seq := fun n => seq (φ (ι n))) (v := v)
    (fun n => hs _) (fun n => hc _) hf
    (fun w => (ht w).comp (hφ.comp hι.tendsto_atTop)) hP
  exact ⟨ι,he ▸ hP⟩

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
