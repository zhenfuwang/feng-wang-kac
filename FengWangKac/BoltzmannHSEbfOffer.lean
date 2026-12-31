import FengWangKac.BoltzmannHSEbfVariation

/-! # A smooth probe compared with the linear cone on each side -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

theorem smooth_above (hf : Density f) (hr : 0 < r) (x : Velocity) :
    sample (smooth r) f x ≤ 4 * sample (cone r) f x := by
  rw [sample,sample,← integral_const_mul]
  refine integral_mono ((smooth_probe hr).int hf x)
    (((probe_cone hr).int hf x).const_mul _) fun v => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (smooth_le hr _) (hf.nonneg _)

theorem smooth_below (hf : Density f) (hr : 0 < r) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ 2*sample (smooth (2*r)) f x := by
  have hp : 0 < 2*r := by positivity
  rw [sample,← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_mono (hf.integrable.indicator measurableSet_closedBall)
    (((smooth_probe hp).int hf x).const_mul _) fun v => ?_
  rw [← mul_assoc]
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv]
    rw [mem_closedBall,dist_eq_norm] at hv
    exact le_mul_of_one_le_left (hf.nonneg _) (by
      linarith [smooth_lower hp (show 2*‖v-x‖ ≤ 2*r by linarith)])
  rw [indicator_of_notMem hv]
  exact mul_nonneg (mul_nonneg (by norm_num) (smooth_mem _ _).1) (hf.nonneg _)

theorem cone_under (hf : Density f) (hr : 0 < r) (x : Velocity) :
    sample (cone r) f x ≤ ∫ v in closedBall x r, f v := by
  rw [sample,← integral_indicator measurableSet_closedBall]
  refine integral_mono ((probe_cone hr).int hf x)
    (hf.integrable.indicator measurableSet_closedBall) fun v => ?_
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv]
    exact mul_le_of_le_one_left (hf.nonneg _) (cone_mem hr _).2
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [cone_zero hr (le_of_not_ge hv),zero_mul]

theorem cone_smoothed (hf : Density f) (hr : 0 < r)
    (hX : 1 ≤ X) (hY : X ≤ Y) (x : Velocity) :
    tapered X (cone r) f x ≤ 2*height Y (smooth (2*r)) f := by
  have hp : 0 < 2*r := by positivity
  refine (at_height hf (probe_cone hr) hX x).trans ?_
  refine (height_mono hf hr le_rfl hX hY).trans ?_
  refine height_le hf (probe_cone hr) (hX.trans hY) fun y => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (at_height hf (smooth_probe hp) (hX.trans hY) y) (by norm_num : (0:ℝ) ≤ 2))
  rw [tapered,tapered,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((cone_under hf hr y).trans (smooth_below hf hr y))
    (gate_nn _ _)

theorem offer_smooth (hf : Density f) (hr : 0 < r) (hK : 1 ≤ K) (X : ℝ) (x : Velocity) :
    Offer X K r (4*(2*(blurCost / K^3)*tapered X (cone (8*K*r)) f x)) (smooth r) f x := by
  intro t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cone_offer hf hr hK X x t ht)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (gate_nn _ _)
  rw [smoothed,smoothed,← integral_const_mul]
  refine integral_mono (smooth_int hf (smooth_probe hr) x t)
    ((smooth_int hf (probe_cone hr) x t).const_mul _) fun z => ?_
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (smooth_above hf hr _) (bump_mem _).1

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
