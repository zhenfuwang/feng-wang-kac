import FengWangKac.BoltzmannHSLxoSmooth

/-! # A smooth product kernel for finite observable lists -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {k : ℕ} {A : Coordinates H (Fin k → ℝ)}
open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : (Fin k → ℝ) → ℝ} {X : Cloud A Ω T C}
variable {y₀ z₀ c : Fin k → ℝ} {ψ : ℝ → ℝ}


theorem Cloud.Bounded.averages (hX : X.Bounded R D) (hs : X.Stable (fun _ => 1))
    (m : Measure (Fin k → ℝ)) [m.IsAddHaarMeasure] (r : ℝ) (hr : 0 < r) :
    ∃ q : Localizer m r, ∀ F, Continuous F → X.Evolves (q.avg F) := by
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (y : Fin k → ℝ) := ∏ i, b (y i)
  have hf : ContDiff ℝ 1 f :=
    (hs.product hX (fun _ => b) (fun _ => b.contDiff)).regular
  have hp (y : Fin k → ℝ) : 0 ≤ f y := Finset.prod_nonneg fun i _ => b.nonneg
  have hz : f 0 ≠ 0 := by
    have hh : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [f,hh]
  have hh (y : Fin k → ℝ) (hy : f y ≠ 0) : ‖y‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    by_contra! hn
    have he : b (y i) = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hn.le)
    exact hy (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Fin k → ℝ) r)
      (fun y hy => by simpa using hh y hy)
  let J := ∫ y, f y ∂m
  have hJ : 0 < J := integral_pos_of_integrable_nonneg_nonzero hf.continuous
    (hf.continuous.integrable_of_hasCompactSupport hc) hp hz
  let q : Localizer m r := ⟨fun y => J⁻¹ * f y,contDiff_const.mul hf,
    fun y => mul_nonneg (inv_nonneg.mpr hJ.le) (hp y),
    by rw [integral_const_mul]; exact inv_mul_cancel₀ hJ.ne',
    fun y hy => hh _ (right_ne_zero_of_mul hy)⟩
  refine ⟨q,fun F hF => X.transmit q hX.obs hX.drift hF ?_⟩
  intro z
  have ht := hs.product hX (fun i y => b (y-z i))
    (fun _ => b.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (ht.good.scale J⁻¹).evolves

end Transport
end FengWangKac.Boltzmann
