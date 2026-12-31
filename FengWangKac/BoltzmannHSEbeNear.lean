import FengWangKac.BoltzmannHSEbeOrder

/-! # The two near-pair regions at an interior smooth-probe contact -/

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

theorem restricted_near (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hZ : Cap f X r B Z)
    (hs : Separation K A L r) (hg : BallGrowth f x r C α) (hc : 0 ≤ C) :
    r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X (smooth r) f x w) ≤
      nearCost B C G L α ν₀ r * Z := by
  have hr := hs.positive
  have hL := hs.long
  have h₀ := hs.small
  have hG := hb.size
  have hχ := gate_nn X x
  have h₁ : 2 ≤ L := by linarith [hs.distant]
  have h₂ := invCost_nn (zero_le_one.trans hf.one) (by linarith [hf.below] : 2*ν₀ < 2)
  have hp := mul_nonneg (show 0 ≤ r^ν₀ by positivity) hχ
  have hm := hg _ (by positivity : 0 < L*r) (le_mul_of_one_le_left hr.le hL)
  rw [Real.mul_rpow (by linarith : 0 ≤ L) hr.le,← mul_assoc] at hm
  rw [near_split hb hγ hf (smooth_probe hr),nearCost,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left
    (smooth_box hb hγ hf hr (by positivity) hm) hp).trans ?_)
    ((mul_le_mul_of_nonneg_left (cross_integral hb hγ hf hr h₁ x) hp).trans ?_)
  · have he := hZ.remote hf hL (by linarith [Real.sqrt_nonneg r]) x
    rw [← box_identity hr]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
    ring
  have he := hZ.remote hf (by linarith : 1 ≤ 16*L) (by linarith) x
  have ht := mul_le_mul he hm (integral_nonneg hf.basic.nonneg)
    (show 0 ≤ 5120*(16*L)^3*Z by have := hZ.positive; positivity)
  rw [← cross_identity hr hγ,mul_assoc _ (5120*(16*L)^3*Z)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity))
  ring

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
