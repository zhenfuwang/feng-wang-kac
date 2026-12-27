import FengWangKac.BoltzmannAngular
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Uniform orthogonal frames and invariance under changes of frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

abbrev VelocityEnd := Velocity →L[ℝ] Velocity
abbrev Frame := unitary VelocityEnd

local instance frameStar : ContinuousStar VelocityEnd :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance frameGroup : IsTopologicalGroup Frame := by infer_instance

theorem isClosed_frames : IsClosed (unitary VelocityEnd : Set VelocityEnd) := by
  have h₁ : IsClosed {x : VelocityEnd | star x * x = 1} :=
    isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have h₂ : IsClosed {x : VelocityEnd | x * star x = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  exact h₁.inter h₂

instance frameCompact : CompactSpace Frame := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : VelocityEnd) 1).of_isClosed_subset isClosed_frames ?_
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact u.opNorm_le_bound zero_le_one fun v =>
    (u.norm_map_of_mem_unitary hu v).trans_le (one_mul _).symm.le

instance frameCountable : SecondCountableTopology Frame := by
  haveI : SecondCountableTopology VelocityEnd := by infer_instance
  infer_instance

def uniformFrame : Measure Frame := Measure.haarMeasure ⊤

instance uniformFrame_prob : IsProbabilityMeasure uniformFrame := by
  constructor
  rw [uniformFrame,← TopologicalSpace.PositiveCompacts.coe_top,Measure.haarMeasure_self]

instance uniformFrame_left : uniformFrame.IsMulLeftInvariant := by
  unfold uniformFrame
  infer_instance

private theorem finite_sigma {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : SigmaFinite μ := by infer_instance

instance uniformFrame_right : uniformFrame.IsMulRightInvariant := by
  constructor
  intro g
  haveI : IsFiniteMeasure (uniformFrame.map (· * g)) := Measure.isFiniteMeasure_map _ _
  haveI : SigmaFinite (uniformFrame.map (· * g)) := finite_sigma _
  apply Eq.symm
  apply (Measure.haarMeasure_eq_iff ⊤ _).mpr
  rw [TopologicalSpace.PositiveCompacts.coe_top,Measure.map_apply (measurable_mul_const _)
    MeasurableSet.univ,preimage_univ,measure_univ]

def frameMap (U : Frame) : Orthogonal := unitary.linearIsometryEquiv U

theorem frame_apply_continuous :
    Continuous (fun p : Frame × Velocity => frameMap p.1 p.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem frame_mul (U V : Frame) (x : Velocity) :
    frameMap (U*V) x = frameMap U (frameMap V x) := rfl

theorem frame_surjective (R : Orthogonal) : ∃ U : Frame, frameMap U = R :=
  unitary.linearIsometryEquiv.surjective R

end FengWangKac.Boltzmann
