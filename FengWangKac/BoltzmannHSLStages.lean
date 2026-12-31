import FengWangKac.BoltzmannHSLStep
import FengWangKac.BoltzmannSpreadHeight

/-! # Covering all velocities in a fixed time budget -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


open Spread

def stage (T : ℝ) (j : ℕ) := T - 2*width j

theorem stage_zero (T : ℝ) : stage T 0 = T-1/16 := by
  norm_num [stage,width]

theorem stage_mem (hT : 1 ≤ T) (j : ℕ) : stage T j ∈ Icc 0 T := by
  unfold stage
  constructor <;> linarith [(width_mem j).1,(width_mem j).2]

theorem stage_succ (T : ℝ) (j : ℕ) : stage T (j+1) = stage T j + width j := by
  unfold stage
  rw [width_succ]
  ring

theorem radius_step (j : ℕ) : Spread.radius (j+1) ≤ 2 * Spread.radius j := by
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hw := (width_mem j).1
  rw [Spread.radius,Spread.outer]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith)).trans hs)
    (zero_le_one.trans (radius_one j))

theorem duration_radius (j : ℕ) : 2 * width j * Spread.radius j ≤ 1 := by
  induction j with
  | zero => norm_num [width,Spread.radius]
  | succ j ih =>
    have hw := (width_mem (j+1)).1
    refine (mul_le_mul_of_nonneg_left (radius_step j) (by positivity : 0 ≤ 2*width (j+1))).trans ?_
    rw [width_succ]
    linarith

def stageCost (B E : ℝ) := 2*B + 2 + √E

theorem stageCost_nonneg (hB : 0 ≤ B) (E : ℝ) : 0 ≤ stageCost B E := by
  unfold stageCost; positivity

theorem bound_cost (hB : 0 ≤ B) (hρ : ρ ∈ Ioc (0:ℝ) 1) (E : ℝ) (j : ℕ) :
    (2*(B + ρ * Spread.radius j) + √E) * (2*width j) ≤ stageCost B E := by
  have hw := (width_mem j).1
  have hr := radius_one j
  have h₁ := mul_le_of_le_one_right (show 0 ≤ 2*B+√E by positivity)
    (show 2*width j ≤ 1 by linarith [(width_mem j).2])
  have h₂ := mul_le_of_le_one_right
    (show 0 ≤ 2*width j*Spread.radius j from mul_nonneg (by positivity) (zero_le_one.trans hr)) hρ.2
  unfold stageCost
  linarith only [h₁,h₂,duration_radius j]

theorem Window.stage_lower (hu : Window u T C a E) (hT : 1 ≤ T)
    (hy : ‖y₀‖ ≤ B) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hm : m ∈ Ioc (0:ℝ) 1)
    (hl : ∀ᵐ v, ‖v-y₀‖ ≤ ρ → m ≤ u (T-1/16) v) (j : ℕ) :
    ∀ᵐ v, ‖v-y₀‖ ≤ ρ * Spread.radius j →
      height (stepFactor (stageCost B E) ρ) m j ≤ u (stage T j) v := by
  induction j with
  | zero => simpa only [stage_zero,Spread.radius,mul_one,height] using hl
  | succ j ih =>
    have hB := (norm_nonneg _).trans hy
    have hr : ρ ≤ ρ * Spread.radius j := le_mul_of_one_le_right hρ.1.le (radius_one j)
    have hs := stage_mem hT j
    have ht := (stage_mem hT (j+1)).2
    rw [stage_succ] at ht
    have hk := stageCost_nonneg hB E
    have hc := bound_cost hB hρ E j
    have hw := (width_mem j).1
    have hp := hρ.1.trans_le hr
    have hc' : (2*(B + ρ * Spread.radius j) + √E) * width j ≤ stageCost B E :=
      (mul_le_mul_of_nonneg_left (by linarith : width j ≤ 2*width j)
        (by positivity)).trans hc
    have he : ρ * Spread.radius (j+1) = Spread.outer (2*width j) (ρ * Spread.radius j) := by
      rw [Spread.radius,Spread.outer,Spread.outer]; ring
    rw [he,height,stage_succ]
    exact hu.step hs.1 ht hy hρ.1 hr hk hc'
      (height_mem (stepFactor_mem hk hρ.1) hm j) (width_mem j) ih

theorem Window.final_levels (hu : Window u T C a E) (hT : 1 ≤ T)
    (hy : ‖y₀‖ ≤ B) (hρ : ρ ∈ Ioc (0:ℝ) 1) (hm : m ∈ Ioc (0:ℝ) 1)
    (hl : ∀ᵐ v, ‖v-y₀‖ ≤ ρ → m ≤ u (T-1/16) v) :
    ∀ᵐ v, ∀ j : ℕ, ‖v-y₀‖ ≤ ρ * Spread.radius j →
      exp (-(stageCost B E)) * height (stepFactor (stageCost B E) ρ) m j ≤ u T v := by
  rw [ae_all_iff]
  intro j
  filter_upwards [hu.stage_lower hT hy hρ hm hl j,hu.persist] with v hv hp hv'
  have hs := stage_mem hT j
  refine (mul_le_mul_of_nonneg_left (hv hv') (exp_pos _).le).trans
    (hp (stage T j) T _ hs.1 hs.2 le_rfl ?_)
  rw [stage,sub_sub_cancel]
  have hB := (norm_nonneg _).trans hy
  have hw := (width_mem j).1
  have hr : ‖v‖ ≤ ‖v-y₀‖ + ‖y₀‖ := by simpa using norm_add_le (v-y₀) y₀
  exact (mul_le_mul_of_nonneg_right
    (add_le_add (by linarith [norm_nonneg v]) le_rfl) (by positivity)).trans
    (bound_cost hB hρ E j)

end HSL
end FengWangKac.Boltzmann
