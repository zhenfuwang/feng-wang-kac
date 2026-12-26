import FengWangKac.MovingLog
import FengWangKac.FrozenTime
import FengWangKac.MovingTestTime

/-!
# Time-dependent testing in Lemma 3.4

For the localized particle solution, the integrated logarithmic test
identity follows from the weak equation. Smoothness at positive times
and the absolute entropy inequality suffice to take the time limit.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {l L G H K : ℝ} {u : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ} {P : ℝ → Configuration N → Configuration N}

theorem weak_logarithmic_test (hN : 0 < N) (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (h₀ : Continuous (u 0)) (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hl : 0 < l) (hL : 0 < L) (hf : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (hsc : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakRelativeScore (F t) (u t) (P t) ∧
      Integrable (dissipationDensity (F t) (absoluteScore (u t) (P t))))
    (ha : AbsoluteEntropyLaw F (fun t => absoluteScore (u t) (P t))) :
    LogTensorTestLaw F u := by
  have hp (t : ℝ) (h : 0 ≤ t) := (hf t h).pos
  have hreg (t : ℝ) (h : 0 < t) : ContDiff ℝ (1 + 1) (u t) :=
    (smooth_density_slice hu h).of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞))))
  have hc (t : ℝ) (h : 0 < t) := contDiff_logGradient (hp t h.le) (hreg t h)
  have hscore : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasWeakScore (F t) (absoluteScore (u t) (P t)) ∧
      Integrable (dissipationDensity (F t) (absoluteScore (u t) (P t))) := by
    filter_upwards [hsc, ae_restrict_mem measurableSet_Ioi] with t h hpos
    have h0 := le_of_lt (show 0 < t from hpos)
    exact ⟨h.1.absolute (hF.integrable h0) (hs t h0) (hc t hpos).continuous, h.2⟩
  have hgen := frozen_log_generator hN hF hs hscore ha (fun t h => hp t h.le) hc hb
    (continuousOn_logGradient hu hp)
  have hm := (movingTestData_logTensor (K := K) hu h₀ ht hl hL hf hb he hgen).admits hF hs
  exact hm.log_law hp (fun r hr => (hreg r hr).differentiable (by norm_num))
    (fun r hr => ((hf r hr.le).meanFlux_regular hl hL (hreg r hr) (hb r hr)).differentiable
      le_rfl) he

end FengWangKac
