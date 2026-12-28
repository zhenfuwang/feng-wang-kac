import FengWangKac.KacProcessSeparation
import FengWangKac.KacProcessSingular

/-! # Global integrability of a pair singularity under a Gaussian envelope -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem gaussian_erase (hc : 0 < c) (V : Configuration N) (i : Fin N) :
    exp (-c * energy V) ≤ ∏ k ∈ univ.erase i, exp (-c * ‖V k‖^2) := by
  rw [← Real.exp_sum,← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i univ)
    (fun k _ _ => sq_nonneg ‖V k‖)).trans ?_
  unfold energy
  exact Finset.sum_le_sum fun k _ => by rw [bracket_sq]; linarith

theorem radial_measurable : Measurable radialCost :=
  Measurable.ite (measurableSet_lt measurable_id.norm measurable_const)
    (measurable_id.norm.pow_const _) measurable_const

theorem gaussian_relative (hne : i ≠ j) (hc : 0 < c) :
    Integrable (fun V : Configuration N => radialCost (V i - V j) * exp (-c * energy V)) := by
  have hm : Measurable (fun V : Configuration N => radialCost (V i - V j)) :=
    radial_measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have he : Measurable (fun V : Configuration N => exp (-c * energy V)) :=
    (measurable_const.mul contDiff_energy.continuous.measurable).exp
  refine (relative_product hne radial_int (gaussian_integrable_velocity hc)).mono
    (hm.mul he).aestronglyMeasurable (ae_of_all _ fun V => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (radial_nonneg _) (exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (gaussian_erase hc V i) (radial_nonneg _)).trans (le_abs_self _)

end FengWangKac.KacProcess
