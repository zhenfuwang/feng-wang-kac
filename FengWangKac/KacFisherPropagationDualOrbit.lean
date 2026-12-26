import FengWangKac.KacFisherPropagationWindow

/-!
# The polynomial orbit as a bounded sequence of linear functionals

Centering by the stationary R removes the constant part of every
generator test. For tests with compact support clipping is inactive
eventually, simultaneously at all mesh times on the chosen interval.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F G φ : Configuration N → ℝ} {W R : RadialWeight N}
  {P : Level → ℕ → Configuration N → ℝ}

def action (W R : RadialWeight N) (hg : Continuous G) : Lp ℝ 1 W.law →L[ℝ] ℝ :=
  KacDual.pairing (clipped_continuous W R hg).aestronglyMeasurable
    (ae_of_all _ (clipped_bound W R G))

theorem action_norm (W R : RadialWeight N) (hg : Continuous G) :
    ‖action W R hg‖ ≤ 1 :=
  KacDual.pairing_norm_le _ _

theorem action_integral (W R : RadialWeight N) (hg : Continuous G)
    (hφ : Integrable φ W.law) (hφ' : Integrable φ R.law) :
    (∫ V, φ V * (R.density V + clipped W R G V * W.density V)) =
      (∫ V, φ V * R.density V) + action W R hg (hφ.toL1 φ) := by
  rw [action,KacDual.pairing_toL1]
  exact (W.centered_integral R hφ hφ' (clipped_continuous W R hg).aestronglyMeasurable
    (ae_of_all _ (clipped_bound W R G))).2

def Orbit.dual (p : Orbit F P) (W R : RadialWeight N) (j : Level) (k : ℕ) :=
  action W R (p.smooth j k).continuous

theorem Orbit.norm_dual (p : Orbit F P) (W R : RadialWeight N) (j : Level) (k : ℕ) :
    ‖p.dual W R j k‖ ≤ 1 := action_norm W R _

namespace Window

variable [NeZero N]

theorem readout (w : Window F W R) (p : Orbit F P) (hk : HasCompactSupport φ)
    (hφ : Integrable φ W.law) (hφ' : Integrable φ R.law) (T : ℝ) :
    ∀ᶠ j in stages, ∀ k : ℕ, (k:ℝ) * stepSize j ≤ T →
      (∫ V, φ V * P j k V) =
        (∫ V, φ V * R.density V) + p.dual W R j k (hφ.toL1 φ) := by
  filter_upwards [w.on_compact p hk.isCompact T] with j hj k ht
  refine Eq.trans ?_ (action_integral W R (p.smooth j k).continuous hφ hφ')
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  by_cases h : φ V = 0
  · simp [h]
  exact congrArg (φ V * ·) (hj k ht V (subset_tsupport φ h)).symm

theorem dual_step (w : Window F W R) (p : Orbit F P) (hf : Continuous F)
    (x : KacTest.space N) (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in stages, Time.Step W.test W.generator (p.dual W R j) (stepSize j) M ε x := by
  have hφ := KacTest.smooth x
  have hk := KacTest.compact x
  have hz : (∫ V, kacGenerator x.val V * R.density V) = 0 :=
    (kacGenerator_integral_weighted hφ hk R.smooth).2
  filter_upwards [p.increment hf hM hφ hk hε,
    w.readout p hk (W.test_integrable x) (R.test_integrable x) (M+1),
    w.readout p (compact_kacGenerator hk) (W.generator_integrable x) (R.generator_integrable x) M]
    with j hi ht hg k h
  have ht' : ((k+1:ℕ):ℝ) * stepSize j ≤ M+1 := by
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add h (scale_le _)
  have he := hi k h
  rw [ht _ ht',ht _ (h.trans (le_add_of_nonneg_right zero_le_one)),hg _ h,
    hz,zero_add,add_sub_add_left_eq_sub] at he
  exact he

theorem dual_limit (w : Window F W R) (p : Orbit F P) (hf : Continuous F) :
    ∃ (v : Lp ℝ 1 W.law →L[ℝ] ℝ) (a : KacEuler.Trajectory W.test W.generator v),
      ∀ t y, Tendsto (fun j => p.dual W R j (frameIndex j t) y) stages (𝓝 (a.value t y)) :=
  Time.compact stages size_pos size_limit (p.dual W R) (p.norm_dual W R) (w.dual_step p hf)

end Window
end FengWangKac.KacFisherPropagation
