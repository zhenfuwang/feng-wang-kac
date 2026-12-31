import FengWangKac.BoltzmannHSLRight
import FengWangKac.BoltzmannHSLHits

/-! # Lower bound for the gain of a ball on the next annulus -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open HardRelaxation

theorem mark_piece (hy : ‖y₀‖ ≤ B) (R : ℝ) : Piece (mark y₀ R) (B+R) := by
  have hm := mark_bounded y₀ R
  refine ⟨hm.measurable,hm.nonneg,⟨1,zero_le_one,hm.le⟩,fun v hv => ?_⟩
  apply indicator_of_notMem
  intro h
  rw [mem_closedBall,dist_eq_norm] at h
  have h' : ‖v‖ ≤ ‖v-y₀‖ + ‖y₀‖ := by simpa using norm_add_le (v-y₀) y₀
  linarith

def shellDensity (ρ ε : ℝ) := π/512*(ε/20) * (ρ/2/(4*π))

theorem shell_row (hy : ‖y₀‖ ≤ B) (hρ : 0 < ρ) (hr : ρ ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : R ≤ ‖v-y₀‖)
    (hv' : ‖v-y₀‖ ≤ Spread.outer ε R) (hw : ‖w-y₀‖ ≤ ε/20*R) :
    shellDensity ρ ε ≤ row (mark y₀ R) (mark y₀ R) (v,w) := by
  have hR := hρ.le.trans hr
  have hs := (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 2)).trans
    (speed_lower hR he' hv hw)
  have hp := mark_piece hy R
  let d := incoming (v,w)
  have hb := belt_area d (by norm_num : |(0:ℝ)| ≤ 1/2)
    (by positivity : 0 < ε/20) (by linarith)
  refine local_lower (belt_meas _ _ _) (measure_ne_top _ _) hb
    (by positivity : 0 ≤ ρ/2/(4*π)) (angle_int hp hp _)
    (fun _ => mul_nonneg (sphereRate.nonneg _) (mul_nonneg (hp.nonneg _) (hp.nonneg _))) ?_
  intro σ hσ
  obtain ⟨h₁,h₂⟩ := both_inputs hR he he' hv' hw hσ
  simp only [product,mark]
  rw [indicator_of_mem (mem_closedBall.mpr (by rwa [dist_eq_norm])),
    indicator_of_mem (mem_closedBall.mpr (by rwa [dist_eq_norm])),mul_one,mul_one]
  exact rate_le _ _ hs

def spreadFactor (ρ : ℝ) := π*4/3 * ((1/20)*ρ)^3 * shellDensity ρ 1

theorem spreadFactor_pos (hρ : 0 < ρ) : 0 < spreadFactor ρ := by
  unfold spreadFactor shellDensity; positivity

theorem shell_gain (hy : ‖y₀‖ ≤ B) (hρ : 0 < ρ) (hr : ρ ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : R ≤ ‖v-y₀‖)
    (hv' : ‖v-y₀‖ ≤ Spread.outer ε R) :
    spreadFactor ρ * ε^4 ≤ gain (mark y₀ R) (mark y₀ R) v := by
  have hB := (norm_nonneg _).trans hy
  have hR := hρ.trans_le hr
  have hp := mark_piece hy R
  have ht := volume_velocity_ball y₀ (show 0 ≤ ε/20*ρ by positivity)
  rw [show spreadFactor ρ * ε^4 = π*4/3 * (ε/20*ρ)^3 * shellDensity ρ ε by
    unfold spreadFactor shellDensity; ring]
  refine local_lower measurableSet_closedBall (isCompact_closedBall _ _).measure_ne_top
    ht.ge (by unfold shellDensity; positivity) (row_int hp hp (by positivity) v)
    (fun _ => row_nonneg hp hp _) ?_
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  exact shell_row hy hρ hr he he' hv hv' (hw.trans (mul_le_mul_of_nonneg_left hr (by positivity)))

end HSL
end FengWangKac.Boltzmann
