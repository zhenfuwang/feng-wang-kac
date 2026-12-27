import FengWangKac.BoltzmannTiltMarginal
import FengWangKac.BoltzmannSoftRadial

/-! # A uniform radial integral for the full very soft range -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

open Sharp MomentGrowth

def radialEnvelope (C : ℝ) := C * (∫ z, fluxSingularity z) + 1

theorem radialEnvelope_pos (hC : 0 ≤ C) : 0 < radialEnvelope C :=
  add_pos_of_nonneg_of_pos (mul_nonneg hC (integral_nonneg (singular_nonneg 1))) one_pos

theorem inverse_square (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (v : Velocity) :
    Expected (velocityLaw f) (fun w => singular 1 (v-w)) (C * ∫ z, fluxSingularity z) := by
  have hs : Integrable (singular 1) := integrable_inverse_square_ball 1
  have hi : Integrable (fun w => singular 1 (v-w)) := (integrable_comp_sub_left _ v).mpr hs
  have hm : Measurable (fun w => singular 1 (v-w)) :=
    (Measurable.indicator (by fun_prop : Measurable (fun z : Velocity => (‖z‖ ^ 2)⁻¹))
      Metric.isClosed_closedBall.measurableSet).comp (measurable_const.sub measurable_id)
  refine expected_density hf hm (fun _ => singular_nonneg _ _)
    ⟨hi.const_mul C,?_⟩ ?_
  · rw [integral_const_mul,integral_sub_left_eq_self (singular 1)]
    exact le_rfl
  intro w
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg.upper_const w) (singular_nonneg _ _)

theorem radial_envelope (hγ : VerySoft γ) (p : Pair) :
    radialFactor γ (Boltzmann.speed p) ≤ singular 1 (Boltzmann.relative p) + 1 := by
  rcases le_total (Boltzmann.speed p) 1 with hs | hs
  · have he : Boltzmann.relative p ∈ Metric.closedBall (0:Velocity) 1 :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hs)
    rw [singular,indicator_of_mem he]
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    simpa only [Real.one_rpow,one_mul] using radialFactor_small hγ.1.le (speed_nonneg p) hs
  rw [radialFactor_order _ (one_pos.trans_le hs)]
  refine le_trans ?_ (le_add_of_nonneg_left (singular_nonneg _ _))
  exact rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hs) (neg_nonpos.mpr hγ.order.1)

theorem radial_expected (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hγ : VerySoft γ) (v : Velocity) :
    Expected (velocityLaw f) (fun w => radialFactor γ (Boltzmann.speed (v,w)))
      (radialEnvelope C) := by
  letI := velocityLaw_prob hf
  exact ((inverse_square hf hg v).add (Expected.const _ 1)).mono
    (by change Measurable (fun w => radialFactor γ ‖v-w‖); unfold radialFactor; fun_prop)
    (fun w => radialFactor_nonneg _ (speed_nonneg _)) (fun w => radial_envelope hγ (v,w))

end Tilt

end Matching

end FengWangKac.Boltzmann
