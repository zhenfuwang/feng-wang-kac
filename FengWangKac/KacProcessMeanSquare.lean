import FengWangKac.KacProcessMomentControl

/-! # A linear mean-square increment estimate -/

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

def budget (W : RadialWeight N) (g : Configuration N → ℝ) : ℝ :=
  ∫ V, ‖g V‖ ∂W.law

theorem budget_nonneg (W : RadialWeight N) (g : Configuration N → ℝ) : 0 ≤ budget W g :=
  integral_nonneg fun _ => norm_nonneg _

namespace Realization

variable (h : Realization (propagator W hn) μ Q X)
include h

theorem mean_le (ht : 0 ≤ t) (hg : Integrable g W.law) :
    (∫ x, g (X t x) ∂Q) ≤ budget W g :=
  (integral_mono (h.comp_int ht hg) (h.comp_int ht hg).norm
    (fun _ => Real.le_norm_self _)).trans (h.integral_norm_le ht hg)

theorem mean_square (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (ha : MomentControl W φ C g) :
    (∫ x, (φ (X t x) - φ (X s x)) ^ 2 ∂Q) ≤ (t-s)*budget W g := by
  have hb := h.square_balance hs hst hc hk
  refine hb.estimate hst (fun r hr => ?_)
  have hp := hs.trans hr.1
  exact (integral_mono (hb.rate r hr) (h.comp_int hp ha.integrable)
    (fun _ => ha.square _ _)).trans (h.mean_le hp ha.integrable)

end Realization

end FengWangKac.KacProcess
