import FengWangKac.BoltzmannReflectedOperator

/-! # Uniform angular bounds and the gain of two powers of relative speed -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

theorem folded_weight (hb : b.Folded) {d y : ℝ} (hp : 0 ≤ d) (hd : d ≤ b y)
    (hy : y ≤ 1) : d*(1-y) ≤ secondWeight b y := by
  by_cases hz : b y = 0
  · rw [le_antisymm (hd.trans_eq hz) hp,secondWeight,hz,mul_zero,zero_mul]
  rw [secondWeight,mul_comm]
  have hh := (hb _ hz).1
  exact mul_le_mul (sub_le_sub_left (pow_le_of_le_one hh hy (by decide)) _)
    hd hp (sub_nonneg.mpr (pow_le_one₀ hh hy))

theorem angular_density_bound (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hC : 0 ≤ C) (hy : |y₁| ≤ C*(1-dot (incoming p) σ)) :
    ‖W (p,σ)*y₁‖ ≤ C * speed p^γ * secondWeight b (dot (incoming p) σ) := by
  have hr := rpow_nonneg (speed_nonneg p) γ
  have hl := b.nonneg (dot (incoming p) σ)
  rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_eq_abs]
  refine (mul_le_mul ((hw _).trans (full_dom b γ p σ)) hy (abs_nonneg _)
    (mul_nonneg hr hl)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (folded_weight hb hl le_rfl (dot_le _ _)) (mul_nonneg hC hr))
  ring

namespace RegularSlice

theorem gain_bound (h : RegularSlice f a m L) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (p : Pair) (σ : Direction) :
    ‖W (p,σ)*reflectedGain f p σ‖ ≤
      softScale m L * radialFactor γ (speed p) * secondWeight b (dot (incoming p) σ) := by
  refine (angular_density_bound hb hw (mul_nonneg (softScale_nonneg _ _) (sq_nonneg _))
    (h.gain_mirror p σ)).trans_eq ?_
  unfold radialFactor
  ring

theorem gain_integrable (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    Integrable (fun σ => W (p,σ)*reflectedGain f p σ) surface := by
  refine ((b.second_integrable (incoming p)).const_mul _).mono' ?_
    (ae_of_all _ (h.gain_bound hb hw p))
  exact ((W.measurable.mul (measurable_reflectedGain h.continuous.measurable)).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem excess_abs (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    |angularExcess W f p| ≤ softScale m L * b.betaTwo * radialFactor γ (speed p) := by
  rw [angularExcess,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← Real.norm_eq_abs]
  have he := norm_integral_le_of_norm_le ((b.second_integrable (incoming p)).const_mul _)
    (ae_of_all _ (h.gain_bound hb hw p))
  rw [integral_const_mul,b.second_integral] at he
  linarith only [he,norm_nonneg (∫ σ, W (p,σ)*reflectedGain f p σ ∂surface)]

theorem log_square_bound (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) (σ : Direction) :
    ‖W (p,σ)*logIncrement f p σ ^ 2‖ ≤
      (softScale m L ^ 2 / 2) * radialFactor γ (speed p) * speed p^2 *
        secondWeight b (dot (incoming p) σ) := by
  have he : |logIncrement f p σ ^ 2| ≤
      softScale m L ^ 2 * speed p^4 / 2 * (1-dot (incoming p) σ) := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (h.log_square p σ).trans_eq (by ring)
  refine (angular_density_bound hb hw (by positivity) he).trans_eq ?_
  unfold radialFactor
  ring

end RegularSlice

end FengWangKac.Boltzmann
