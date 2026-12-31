import FengWangKac.BoltzmannAppendixComparison

/-! # A joint velocity envelope for the radial exponent -/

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

def coefficient (M : ℝ) (b : Angular) (p : Pair) :=
  M * M * (tail 4 p.1 * tail 4 p.2) * cost p * b.betaTwo

def envelope (M : ℝ) (b : Angular) (s : ℝ) (p : Pair) :=
  speed p ^ s * coefficient M b p

theorem coefficient_nonneg (M : ℝ) (b : Angular) (p : Pair) :
    0 ≤ coefficient M b p :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg M)
    (mul_nonneg (tail_pos _ _).le (tail_pos _ _).le)) (cost_nonneg p)) b.second_pos.le

theorem envelope_nonneg (M : ℝ) (b : Angular) (s : ℝ) (p : Pair) :
    0 ≤ envelope M b s p :=
  mul_nonneg (Real.rpow_nonneg (speed_nonneg p) _) (coefficient_nonneg M b p)

theorem envelope_meas (M : ℝ) (b : Angular) (s : ℝ) : Measurable (envelope M b s) := by
  have hc : Continuous cost := by
    have := continuous_speed
    unfold cost
    fun_prop
  have ht := (tail_continuous 4).measurable
  exact (continuous_speed.measurable.pow_const s).mul
    (((measurable_const.mul ((ht.comp measurable_fst).mul
      (ht.comp measurable_snd))).mul hc.measurable).mul measurable_const)

theorem envelope_radial (hs : VerySoft s) (M : ℝ) (b : Angular) (p : Pair) :
    envelope M b s p ≤ (M * M * tail 4 p.1 * b.betaTwo * 10) * Decay.radial 4 s p.1 p.2 := by
  have hn := mul_nonneg (mul_nonneg (mul_self_nonneg M) (tail_pos 4 p.1).le)
    b.second_pos.le
  unfold envelope coefficient
  linarith only [mul_le_mul_of_nonneg_left (cost_radial hs 4 p) hn]

theorem envelope_section (hs : VerySoft s) (M : ℝ) (b : Angular) (v : Velocity) :
    Integrable (fun w => envelope M b s (v,w)) :=
  ((radial_int (k := 4) le_rfl hs v).integrable.const_mul
    (M * M * tail 4 v * b.betaTwo * 10)).mono'
    ((envelope_meas M b s).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_of_nonneg (envelope_nonneg M b s (v,w))).trans_le
      (envelope_radial hs M b (v,w)))

theorem envelope_int (hs : VerySoft s) (M : ℝ) (b : Angular) :
    Integrable (envelope M b s) (volume.prod volume) := by
  have hm := envelope_meas M b s
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (envelope_section hs M b), ?_⟩
  refine ((tail_int (k := 4) le_rfl).const_mul
    (M * M * b.betaTwo * 10 * Decay.mass 4 s)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with v
  have hn := mul_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg M) (tail_pos 4 v).le)
    b.second_pos.le) (show (0 : ℝ) ≤ 10 by norm_num)
  have he := (radial_int (k := 4) le_rfl hs v).scale hn
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (integral_mono (envelope_section hs M b v).norm he.integrable
    (fun w => (Real.norm_of_nonneg (envelope_nonneg M b s (v,w))).trans_le
      (envelope_radial hs M b (v,w)))).trans (he.le.trans_eq ?_)
  ring

end Exponent

end Appendix
end FengWangKac.Boltzmann
