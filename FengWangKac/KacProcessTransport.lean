import FengWangKac.KacProcessExistence
import FengWangKac.KacProcessPropagator

/-! # The particle evolution with a finite initial measure -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

open Classical in
def flow (W : RadialWeight N) (μ : Measure (Configuration N)) :=
  if hm : μ ≤ W.law then (density_packet hm).evolve.choose else (0 : ℝ → Configuration N → ℝ)

def transport (W : RadialWeight N) (t : ℝ) (μ : Measure (Configuration N)) :=
  law (flow W μ t)

theorem flow_spec (hm : μ ≤ W.law) : Curve W (flow W μ) ∧
    flow W μ 0 =ᵐ[volume] density μ := by
  rw [flow,dif_pos hm]
  exact (density_packet hm).evolve.choose_spec

theorem transport_start (hm : μ ≤ W.law) : transport W 0 μ = μ := by
  letI := isFiniteMeasure_of_le _ hm
  exact (law_congr (flow_spec hm).2).trans
    (law_density ((Measure.absolutelyContinuous_of_le hm).trans W.law_ac))

theorem transport_bound (hm : μ ≤ W.law) (ht : 0 ≤ t) : transport W t μ ≤ W.law :=
  ((flow_spec hm).1.packet t ht).law_le

theorem transport_mass (hm : μ ≤ W.law) (ht : 0 ≤ t) :
    transport W t μ univ = μ univ := by
  have h := (flow_spec hm).1
  have hi := isFiniteMeasure_of_le _ (transport_bound hm ht)
  have hj := isFiniteMeasure_of_le _ hm
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (transport W t μ) univ)
    (measure_ne_top μ univ)).mp
  change (law (flow W μ t)).real univ = μ.real univ
  rw [(h.packet t ht).total,h.mass ht,← (h.packet 0 le_rfl).total]
  exact congrArg (fun m => m.real univ) (transport_start hm)

theorem transport_of_curve (hn : 0 < N) (hm : μ ≤ W.law)
    (h : Curve R F) (he : law (F 0) = μ) (ht : 0 ≤ t) : transport W t μ = law (F t) := by
  refine law_congr ((flow_spec hm).1.unique h hn ((flow_spec hm).2.trans ?_) ht)
  rw [← he]
  exact (h.packet 0 le_rfl).density_eq

end FengWangKac.KacProcess
