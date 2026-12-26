import FengWangKac.KacFisherPropagationDualOrbit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Identification of the initial trace

The polynomial orbit converges against every compactly supported
continuous observable at time zero. This determines the initial
density of a limiting orbit without requiring pointwise representatives
of its weak-star limits.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F φ : Configuration N → ℝ} {G : ℝ → Configuration N → ℝ}
  {P : Level → ℕ → Configuration N → ℝ}

def Endpoint (P : Level → ℕ → Configuration N → ℝ) (G : ℝ → Configuration N → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ∀ φ : Configuration N → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun j => ∫ V, φ V * P j (frameIndex j t) V) stages (𝓝 (∫ V, φ V * G t V))

theorem Orbit.initial_limit [NeZero N] (p : Orbit F P) (hf : Continuous F)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun j => ∫ V, φ V * P j (frameIndex j 0) V) stages (𝓝 (∫ V, φ V * F V)) := by
  have hz := (size_limit.pow 2).mul_const (∫ V, |φ V|)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
  have hh : ∀ᶠ j : Level in stages, tsupport φ ⊆ lowEnergy j.1 N :=
    all_stages ((exhaust hk.isCompact).mono fun _ hr => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => hr)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh,hz.eventually (gt_mem_nhds hε)] with j hj h
  refine lt_of_le_of_lt ?_ h
  rw [show frameIndex j 0 = 0 by simp [frameIndex,Time.index],dist_eq_norm,← integral_sub
    ((hφ.mul (p.smooth j 0).continuous).integrable_of_hasCompactSupport hk.mul_right)
    ((hφ.mul hf).integrable_of_hasCompactSupport hk.mul_right),← integral_const_mul]
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hk
  refine norm_integral_le_of_norm_le (hi.abs.const_mul _) (ae_of_all _ fun V => ?_)
  by_cases hv : φ V = 0
  · simp [hv]
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_comm (stepSize j ^ 2)]
  exact mul_le_mul_of_nonneg_left
    ((p j.1 j.2.1 j.2.2).initial.density V (hj (subset_tsupport _ hv))) (abs_nonneg _)

theorem Endpoint.initial [NeZero N] (e : Endpoint P G) (p : Orbit F P) (hf : Continuous F)
    (hi : Integrable (G 0)) : G 0 =ᵐ[volume] F := by
  apply ae_eq_of_integral_contDiff_smul_eq hi.locallyIntegrable hf.locallyIntegrable
  intro φ hφ hk
  exact tendsto_nhds_unique (e 0 le_rfl φ hφ.continuous hk) (p.initial_limit hf hφ.continuous hk)

theorem Endpoint.congr (e : Endpoint P G) {H : ℝ → Configuration N → ℝ}
    (h : ∀ t, 0 ≤ t → G t =ᵐ[volume] H t) : Endpoint P H := by
  intro t ht φ hφ hk
  have he : (∫ V, φ V * G t V) = ∫ V, φ V * H t V :=
    integral_congr_ae ((EventuallyEq.rfl : φ =ᵐ[volume] φ).mul (h t ht))
  rw [← he]
  exact e t ht φ hφ hk

end FengWangKac.KacFisherPropagation
