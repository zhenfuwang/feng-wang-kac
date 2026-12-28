import FengWangKac.KacProcessTransport

/-! # Semigroup and additivity of the finite particle evolution -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

theorem transport_add (hn : 0 < N) (hm : μ+ν ≤ W.law) (ht : 0 ≤ t) :
    transport W t (μ+ν) = transport W t μ + transport W t ν := by
  have hμ : μ ≤ W.law := (Measure.le_add_right le_rfl).trans hm
  have hν : ν ≤ W.law := (Measure.le_add_left le_rfl).trans hm
  have h := (flow_spec hμ).1
  have k := (flow_spec hν).1
  refine (transport_of_curve hn hm (h.add k) ?_ ht).trans
    ((h.packet t ht).law_add (k.packet t ht))
  exact ((h.packet 0 le_rfl).law_add (k.packet 0 le_rfl)).trans
    (congrArg₂ (· + ·) (transport_start hμ) (transport_start hν))

private theorem transport_shift (hn : 0 < N) (h : Curve W F) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transport W t (law (F s)) = law (F (s+t)) := by
  have he : law ((fun r => F (s+r)) 0) = law (F s) := by
    dsimp only
    rw [add_zero]
  exact transport_of_curve (F := fun r => F (s+r)) (R := W)
    hn (h.packet s hs).law_le (h.shift hs) he ht

theorem transport_compose (hn : 0 < N) (hm : μ ≤ W.law) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transport W t (transport W s μ) = transport W (s+t) μ := by
  change transport W t (law (flow W μ s)) = law (flow W μ (s+t))
  exact transport_shift hn (flow_spec hm).1 hs ht

def propagator (W : RadialWeight N) (hn : 0 < N) : Propagator W.law where
  act := transport W
  bound := by intro μ hm t ht; exact transport_bound hm ht
  start := fun hm => transport_start hm
  mass := by intro μ hm t ht; exact transport_mass hm ht
  add := by intro μ ν hm t ht; exact transport_add hn hm ht
  compose := by intro μ hm s t hs ht; exact transport_compose hn hm hs ht

end FengWangKac.KacProcess
