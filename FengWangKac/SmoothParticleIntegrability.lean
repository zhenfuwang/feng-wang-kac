import FengWangKac.SmoothParticleCutoff

/-!
# Integrability of the cutoff dissipation

The uncut smooth density has bounded logarithmic derivatives on each
compact set. The localized cost has an additional cutoff derivative
which is controlled in integral even where the cutoff vanishes.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {u χ : Configuration N → ℝ} {ψ : ℝ → ℝ} {p : ℝ}

theorem field_continuous (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 < u V) :
    Continuous (field u) :=
  continuous_pi fun i => (contDiff_particleGradient (hu.log fun V => (hp V).ne') i).continuous

theorem cost_continuousAt (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 < u V)
    {V : Configuration N} (hV : Function.Injective V) :
    ContinuousAt (dissipationDensity u (field u)) V := by
  unfold dissipationDensity collisionForm
  refine ContinuousAt.div_const (ContinuousAt.mul ?_ hu.continuous.continuousAt) _
  apply ContinuousAt.div_const
  refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j hj => ?_
  have he := hV.ne (Finset.mem_filter.mp hj).2.ne
  have hn : ‖V i - V j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  have hg (k : Fin N) : Continuous (fun W => field u W k) :=
    (continuous_apply _).comp (field_continuous hu hp)
  change ContinuousAt (fun W => pairCost W (field u W) i j) V
  unfold pairCost coulomb
  fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn)


theorem weighted_cost_integrable (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 < u V)
    (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hs : ∀ V ∈ tsupport χ, Function.Injective V) :
    Integrable (fun V => χ V * dissipationDensity u (field u) V) := by
  apply Continuous.integrable_of_hasCompactSupport _ hk.mul_right
  apply continuous_iff_continuousAt.mpr
  intro V
  by_cases h : V ∈ tsupport χ
  · exact hc.continuousAt.mul (cost_continuousAt hu hp (hs _ h))
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with W hw
    exact (congrArg (· * _) (show χ W = 0 from hw)).trans (zero_mul _)

theorem cutoffEnergy_integrable (hk : HasCompactSupport ψ) (n : ℕ) :
    Integrable (cutoffEnergy (N := N) ψ (diagonalCutoff n)) :=
  (diagonalCutoff_energy_integrable (hasCompactSupport_comp_energy hk) n).integrable_indicator
    (isClosed_tsupport _).measurableSet

theorem cutoffEnergy_limit (hk : HasCompactSupport ψ) :
    Filter.Tendsto (fun n => ∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff n) V)
      Filter.atTop (𝓝 0) := by
  simp only [cutoffEnergy,integral_indicator (isClosed_tsupport _).measurableSet]
  exact diagonalCutoff_energy_tendsto (hasCompactSupport_comp_energy hk)

end FengWangKac.SmoothParticle
