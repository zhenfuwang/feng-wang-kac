import FengWangKac.BoltzmannHSLjEnvelope

/-! # Continuity in the power of relative speed at the level of majorants -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open Sums
open Decay

variable {b : Angular} {γ ε M L s t a : ℝ}
variable {g : Velocity → ℝ} {p : Pair} {v w : Velocity}


namespace Exponent

def discrepancy (M : ℝ) (b : Angular) (γ s : ℝ) (p : Pair) :=
  |envelope M b s p - envelope M b γ p|

theorem discrepancy_int (hγ : VerySoft γ) (hs : VerySoft s) (M : ℝ) (b : Angular) :
    Integrable (discrepancy M b γ s) (volume.prod volume) :=
  ((envelope_int hs M b).sub' (envelope_int hγ M b)).abs

theorem discrepancy_section (hγ : VerySoft γ) (hs : VerySoft s) (M : ℝ)
    (b : Angular) (v : Velocity) :
    Integrable (fun w => discrepancy M b γ s (v,w)) :=
  ((envelope_section hs M b v).sub' (envelope_section hγ M b v)).abs

theorem envelope_cont (M : ℝ) (b : Angular) (p : Pair) :
    Continuous (fun s => envelope M b s p) := by
  by_cases hp : speed p = 0
  · simp [envelope, coefficient, cost, hp]
    exact continuous_const
  exact (Real.continuous_const_rpow hp).mul continuous_const

theorem discrepancy_bound (ha : a ≤ s) (ht : s ≤ t) (M : ℝ)
    (b : Angular) (γ : ℝ) (p : Pair) :
    ‖discrepancy M b γ s p‖ ≤ envelope M b a p + envelope M b t p +
      envelope M b γ p := by
  rw [discrepancy, Real.norm_eq_abs, abs_abs]
  have h := abs_sub (envelope M b s p) (envelope M b γ p)
  rw [abs_of_nonneg (envelope_nonneg M b s p), abs_of_nonneg (envelope_nonneg M b γ p)] at h
  refine h.trans (add_le_add_right ?_ _)
  by_cases hp : speed p = 0
  · simp [envelope, coefficient, cost, hp]
  rcases le_total (speed p) 1 with he | he
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ((speed_nonneg p).lt_of_ne (Ne.symm hp)) he ha)
      (coefficient_nonneg M b p)) (envelope_nonneg M b t p)
  exact le_add_of_nonneg_of_le (envelope_nonneg M b a p)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le he ht)
      (coefficient_nonneg M b p))

theorem discrepancy_limit (hγ : VerySoft γ) (M : ℝ) (b : Angular) :
    Tendsto (fun s => ∫ p, discrepancy M b γ s p ∂(volume.prod volume))
      (𝓝[Ioc (-3 : ℝ) (-2)] γ) (𝓝 0) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hγ.1
  have h₀ : VerySoft a := ⟨ha, ha'.le.trans hγ.2⟩
  have h₁ : VerySoft (-2 : ℝ) := by constructor <;> norm_num
  have hi := ((envelope_int h₀ M b).add'' (envelope_int h₁ M b)).add'' (envelope_int hγ M b)
  suffices Tendsto (fun s => ∫ p, discrepancy M b γ s p ∂(volume.prod volume))
      (𝓝[Ioc (-3 : ℝ) (-2)] γ)
      (𝓝 (∫ _ : Pair, (0:ℝ) ∂(volume.prod volume))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall (fun s =>
      ((envelope_meas M b s).sub (envelope_meas M b γ)).abs.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds ha').filter_mono
      nhdsWithin_le_nhds] with s hs hs'
    exact ae_of_all _ (discrepancy_bound hs'.le hs.2 M b γ)
  filter_upwards with p
  have he := ((envelope_cont M b p).continuousAt (x := γ)).tendsto
  simpa only [discrepancy, sub_self, abs_zero] using
    (he.sub (tendsto_const_nhds (x := envelope M b γ p))).abs.mono_left nhdsWithin_le_nhds

end Exponent

end Appendix
end FengWangKac.Boltzmann
