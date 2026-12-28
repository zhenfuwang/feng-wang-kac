import FengWangKac.KacProcessGridRegular

/-! # The continuous modification agrees at every fixed nonnegative time -/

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

open Grid

def version (X : ℝ → Ω → Configuration N) (t : ℝ) (x : Ω) : Configuration N :=
  path (fun r => X r x) t

namespace Realization

variable (h : Realization (propagator W hn) μ Q X)
include h

theorem version_measurable (t : ℝ) : Measurable (version X t) :=
  measurable_path h.measurable t

variable [IsFiniteMeasure Q]

theorem version_continuous : ∀ᵐ x ∂Q, ContinuousOn (fun t => version X t x) (Ici 0) :=
  h.grid_regular.mono (fun _ hx => hx.continuous)

theorem version_eq (ht : 0 ≤ t) : version X t =ᵐ[Q] X t := by
  have he := ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    Grid.fixed (h.fourth_moment (probe_smooth m i k) (probe_compact m i k)) ht
  filter_upwards [he,h.grid_regular] with x hx hr
  apply probe_separates
  intro m i k
  exact tendsto_nhds_unique
    (((probe_smooth m i k).continuous.tendsto _).comp (hr.tendsto ht)) (hx m i k)

end Realization

end FengWangKac.KacProcess
