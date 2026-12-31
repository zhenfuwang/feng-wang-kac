import FengWangKac.BoltzmannHSUTail
import FengWangKac.BoltzmannOutwardBall

/-! # A uniform lower bound on the hard-sphere collision frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

open Metric

def cross (f : Velocity → ℝ) (v w : Velocity) := speed (v,w) * f w
def frequency (f : Velocity → ℝ) (v : Velocity) := ∫ w, cross f v w

theorem Finite.cross_int (hf : Finite f) (v : Velocity) : Integrable (cross f v) := by
  have hm : Measurable (cross f v) :=
    (continuous_speed.measurable.comp (measurable_const.prodMk measurable_id)).mul hf.meas
  refine ((hf.density.const_mul ‖v‖).add'' hf.first_int).mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [cross,Real.norm_of_nonneg (mul_nonneg (speed_nonneg _) (hf.pos w)),first]
  have hs : speed (v,w) ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
  linarith only [mul_le_mul_of_nonneg_right hs (hf.pos w)]

theorem frequency_linear (hf : Finite f) (hk : KineticBound f E) (v : Velocity) :
    ‖v‖ ≤ frequency f v + √E := by
  have h : (∫ w, ‖v‖ * f w) ≤ (∫ w, cross f v w + f w * ‖w‖) := by
    refine integral_mono (hf.density.const_mul _) ((hf.cross_int v).add'' hk.first_int) fun w => ?_
    have hs : ‖v‖ ≤ speed (v,w) + ‖w‖ := norm_le_norm_sub_add v w
    unfold cross
    linarith only [mul_le_mul_of_nonneg_right hs (hf.pos w)]
  rw [integral_const_mul,hk.mass,mul_one,integral_add (hf.cross_int v) hk.first_int] at h
  exact h.trans (add_le_add le_rfl hk.first_bound)

theorem small_radius (K : ℝ) :
    ∃ r > (0:ℝ), (π * 4 / 3) * r^3 * K ≤ 1/4 := by
  have h : Continuous (fun x : ℝ => (π * 4 / 3) * x^3 * K) := by fun_prop
  have ht := h.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), (0:ℝ) < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hp.and
    (ht.tendsto.eventually (gt_mem_nhds (by norm_num : (π*4/3)*(0:ℝ)^3*K < 1/4)))).exists
  exact ⟨r,hr,hr'.le⟩

theorem frequency_floor (hf : Finite f) (hk : KineticBound f E)
    (hK : 0 < K) (ht : (∫ w, trunc K f w) ≤ 1/4)
    (hr : 0 < r) (hs : (π * 4 / 3) * r^3 * K ≤ 1/4) (v : Velocity) :
    r/2 ≤ frequency f v := by
  let S := closedBall v r
  have hm : MeasurableSet S := measurableSet_closedBall
  let H := S.indicator (fun _ => K)
  have hi : Integrable H := (integrableOn_const
    (C := K) (isCompact_closedBall v r).measure_lt_top.ne).integrable_indicator hm
  have he : (∫ w, H w) ≤ 1/4 := by
    unfold H S
    rw [integral_indicator hm,setIntegral_const,volume_velocity_ball v hr.le,smul_eq_mul]
    exact hs
  have ht' := (hf.trunc K).density
  have hpos (w) : 0 ≤ H w := indicator_nonneg (fun _ _ => hK.le) _
  have h (w) : r * f w ≤ cross f v w + r * (H w + trunc K f w) := by
    have hp := (hf.trunc K).pos w
    have hc : 0 ≤ cross f v w := mul_nonneg (speed_nonneg _) (hf.pos w)
    by_cases hw : w ∈ S
    · apply le_add_of_nonneg_of_le hc
      apply mul_le_mul_of_nonneg_left _ hr.le
      unfold H
      rw [indicator_of_mem hw,trunc]
      split_ifs with hle
      · exact le_add_of_nonneg_left hK.le
      exact (not_le.mp hle).le.trans (le_add_of_nonneg_right le_rfl)
    apply le_add_of_le_of_nonneg _ (mul_nonneg hr.le (add_nonneg (hpos w) hp))
    have hl : r ≤ speed (v,w) := by
      change w ∉ closedBall v r at hw
      rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
      exact (not_le.mp hw).le
    exact mul_le_mul_of_nonneg_right hl (hf.pos w)
  have hi' := (hi.add'' ht').const_mul r
  have hy := integral_mono (hf.density.const_mul _) ((hf.cross_int v).add'' hi') h
  rw [integral_const_mul,hk.mass,integral_add (hf.cross_int v) hi',integral_const_mul,
    integral_add hi ht'] at hy
  unfold frequency
  linarith only [hy,mul_le_mul_of_nonneg_left (add_le_add he ht) hr.le]

theorem uniform_frequency (hf : TwoGaussians f c C a A) (E : ℝ) :
    ∃ η > (0:ℝ), ∀ T C' a' u, HSE.Strip u T C' a' E → u 0 = f →
      ∀ t ∈ Icc 0 T, ∀ v, η*(1+‖v‖) ≤ frequency (u t) v := by
  obtain ⟨K,hK,ht⟩ := HSE.tight_density hf E (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨r,hr,hs⟩ := small_radius K
  refine ⟨r/(r + 2*(1+√E)),by positivity,?_⟩
  intro T C' a' u hu h₀ t h v
  have hk := hu.kinetic t h
  have hi := finite_base hk (hu.slice t)
  have hl := frequency_linear hi hk v
  have hm := frequency_floor hi hk hK (ht T C' a' u hu h₀ t h) hr hs v
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl hr.le,
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1 + √E)]

end FengWangKac.Boltzmann.HSU
