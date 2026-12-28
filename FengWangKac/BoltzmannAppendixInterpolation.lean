import FengWangKac.BoltzmannAppendixUniform

/-! # Uniform control of spatial derivatives by finite differences -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Decay

def curvaturePrice (C a L : ℝ) := |incrementPrice C a L 0|+1

theorem curvaturePrice_pos (C a L : ℝ) : 0 < curvaturePrice C a L :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos

theorem derivative_variation (h : LogSlice f c C a A L) (hv : ‖w-v‖ ≤ 1) :
    ‖fderiv ℝ f w - fderiv ℝ f v‖ ≤ curvaturePrice C a L * ‖w-v‖ := by
  have hs := ((slice_increments h hv 0).derivative.value v)
  rw [inc_derivative _ (slice_first h 0).smooth,inc,add_sub_cancel,tail,pow_zero,inv_one,mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

theorem density_remainder (h : LogSlice f c C a A L) (v : Velocity) (hx : ‖ξ‖ ≤ 1) :
    |f (v+ξ) - f v - fderiv ℝ f v ξ| ≤ curvaturePrice C a L * ‖ξ‖^2 := by
  have hd := (slice_first h 0).smooth
  have he := (convex_closedBall v ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd z) (φ := fderiv ℝ f v) (C := curvaturePrice C a L * ‖ξ‖)
    (fun z hz => by
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact (derivative_variation h (hz.trans hx)).trans
        (mul_le_mul_of_nonneg_left hz (curvaturePrice_pos _ _ _).le))
    (Metric.mem_closedBall_self (norm_nonneg ξ))
    (show v+ξ ∈ Metric.closedBall v ‖ξ‖ by simp [Metric.mem_closedBall,dist_eq_norm])
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at he
  exact he

theorem derivative_difference (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hd : ∀ v, |f v-g v| ≤ δ) (hr : r ∈ Ioc (0:ℝ) 1) (v : Velocity)
    (hξ : ‖ξ‖ = 1) :
    r * ‖(fderiv ℝ f v - fderiv ℝ g v) ξ‖ ≤ 2*δ + 2*curvaturePrice C a L*r^2 := by
  have hx : ‖r • ξ‖ = r := by rw [norm_smul,hξ,Real.norm_of_nonneg hr.1.le,mul_one]
  have h₁ := density_remainder hf v (hx.trans_le hr.2)
  have h₂ := density_remainder hg v (hx.trans_le hr.2)
  rw [hx,map_smul,smul_eq_mul] at h₁ h₂
  have hh := hd (v+r • ξ)
  have hi := hd v
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs,← abs_of_pos hr.1,← abs_mul]
  simp only [abs_of_pos hr.1]
  rw [abs_le] at h₁ h₂ hh hi ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hh.1,hh.2,hi.1,hi.2]

end Appendix

end FengWangKac.Boltzmann
