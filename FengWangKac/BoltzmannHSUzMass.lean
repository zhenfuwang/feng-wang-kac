import FengWangKac.BoltzmannHSUzCone
import FengWangKac.BoltzmannRelaxationPartner

/-! # Macroscopic partner mass in a quantitative nondegenerate sector -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

structure Parameters (R K B T r A : ℝ) : Prop where
  truncation : 0 < T
  radius : 0 < A
  high : R + 1 + T ≤ A
  moments : 4*(K+B) ≤ T^2
  aperture : r ∈ Ioc (0:ℝ) 1
  small : T * coneCost r A ≤ 1/4

theorem parameters (R K B : ℝ) : ∃ T r A, Parameters R K B T r A := by
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (4*(K+B))))).exists
  let A := |R| + 1 + T
  obtain ⟨r,hr,hc⟩ := choose_cone A T
  exact ⟨T,r,A,hT,by unfold A; positivity,by unfold A; linarith only [le_abs_self R],h,hr,hc⟩

def suitable (v : Velocity) (d : Direction) (r A : ℝ) :=
  {w : Velocity | speed (v,w) < A} \ bad v d r A

theorem suitable_meas (v : Velocity) (d : Direction) (r A : ℝ) :
    MeasurableSet (suitable v d r A) := by
  have hm : Measurable (fun w : Velocity => (v,w)) := measurable_const.prodMk measurable_id
  exact ((continuous_speed.measurable.comp hm) measurableSet_Iio).diff (bad_meas _ _ _ _)

theorem sparse (hT : 0 < T) (h : T ≤ s) (hp : 0 ≤ m) :
    m ≤ 1/T^2 * (s^2*m) := by
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,one_mul]
  exact pow_le_pow_left₀ hT.le h 2

theorem Parameters.split (h : Parameters R K B T r A) (hf : PositiveDensity f)
    (hv : ‖v‖ ≤ R+1) (d : Direction) (w : Velocity) :
    f w ≤ (suitable v d r A).indicator f w +
      (1/T^2 * (Relaxation.weight 2 f w + f w^3) +
        T * (bad v d r A).indicator (fun _ => (1:ℝ)) w) := by
  have hp := (hf.pos w).le
  have hT := h.truncation
  have hi : 0 ≤ (bad v d r A).indicator (fun _ => (1:ℝ)) w :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have h₁ : 0 ≤ Relaxation.weight 2 f w := by
    unfold Relaxation.weight
    have := bracket_pos w
    positivity
  have h₂ : 0 ≤ f w^3 := pow_nonneg hp _
  have hi' : 0 ≤ (suitable v d r A).indicator f w :=
    indicator_nonneg (fun _ _ => (hf.pos _).le) _
  by_cases hw : w ∈ suitable v d r A
  · rw [indicator_of_mem hw]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le hi'
  by_cases ha : speed (v,w) < A
  · have he : w ∈ bad v d r A := by
      by_contra h'
      exact hw ⟨ha,h'⟩
    rw [indicator_of_mem he,mul_one]
    rcases le_total (f w) T with h'|h'
    · exact le_add_of_nonneg_of_le (by positivity) h'
    apply le_add_of_le_of_nonneg _ hT.le
    simpa only [← pow_succ] using (sparse hT h' hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) (show 0 ≤ 1/T^2 by positivity))
  have he : T ≤ bracket w := by
    have hx : speed (v,w) ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
    linarith only [hv,hx,h.high,not_lt.mp ha,norm_le_bracket w]
  apply le_add_of_le_of_nonneg _ (mul_nonneg hT.le hi)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂)
    (by positivity : 0 ≤ 1/T^2))
  simpa only [Relaxation.weight,mul_comm] using sparse hT he hp

theorem Parameters.mass (h : Parameters R K B T r A) (hf : PositiveDensity f)
    (hv : ‖v‖ ≤ R+1) (d : Direction)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun w => f w^3) B) :
    1/2 ≤ ∫ w in suitable v d r A, f w := by
  have hi := hf.integrable.indicator (suitable_meas v d r A)
  have hh : Expected volume ((bad v d r A).indicator (fun _ => (1:ℝ))) (coneCost r A) := by
    refine ⟨(integrableOn_const (bad_finite v d r A)).integrable_indicator
      (bad_meas v d r A),?_⟩
    rw [integral_indicator (bad_meas _ _ _ _),setIntegral_const,smul_eq_mul,mul_one]
    exact bad_bound _ _ h.aperture h.radius
  have hT := h.truncation
  have hj := ((hk.add hb).scale (show 0 ≤ 1/T^2 by positivity)).add (hh.scale hT.le)
  have hl := integral_mono hf.integrable (hi.add'' hj.integrable) (h.split hf hv d)
  rw [hf.mass,integral_add hi hj.integrable,integral_indicator (suitable_meas _ _ _ _)] at hl
  have he : 1/T^2 * (K+B) ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h.moments]
  linarith only [hl,hj.le,he,h.small]

end Fisher.LocalCap
end FengWangKac.Boltzmann
