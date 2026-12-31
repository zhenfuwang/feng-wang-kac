import FengWangKac.BoltzmannHSEamMajor

/-! # Scale separation and extraction of a radial partner reserve -/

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

structure Separation (K A L r : ℝ) : Prop where
  band : 1 ≤ K
  angle : 4*K ≤ A
  gap : 16*A ≤ L
  small : 32*L*r ≤ √r
  unit : √r ≤ 1
  positive : 0 < r

namespace Separation
variable (hsep : Separation K A L r)
include hsep

theorem large : 4 ≤ A := by linarith [hsep.band,hsep.angle]

theorem mid : 1 ≤ A := by linarith [hsep.large]

theorem distant : 64 ≤ L := by linarith [hsep.large,hsep.gap]

theorem long : 1 ≤ L := by linarith [hsep.distant]

theorem near : 16*L*r ≤ 1 := by linarith [hsep.small,hsep.unit]

theorem band_small : 2*(K*r) ≤ 1 := by
  have he : 2*K ≤ 32*L := by linarith [hsep.band,hsep.angle,hsep.gap]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right he hsep.positive.le).trans
    (hsep.small.trans hsep.unit))

theorem support : L*r < 1 := by linarith [hsep.near]

theorem frozen : 16*A*r ≤ √r := by
  exact (mul_le_mul_of_nonneg_right (show 16*A ≤ 32*L by linarith [hsep.gap,hsep.long])
    hsep.positive.le).trans hsep.small

theorem short : 32*r ≤ √r := by
  linarith only [hsep.small,mul_le_mul_of_nonneg_right hsep.long hsep.positive.le]

theorem radius : 0 < K*r := mul_pos (zero_lt_one.trans_le hsep.band) hsep.positive

end Separation

def Floor (f : Velocity → ℝ) (X κ : ℝ) : Prop :=
  ∀ᵐ w ∂volume, ‖w‖ ≤ X+2 → 8*κ ≤ f w

theorem floor_weight (hf : Density f) (hγ : γ ∈ Icc (-3:ℝ) 0) (hκ : 0 ≤ κ₀)
    (hx : ‖x‖ ≤ X) (hw : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w) :
    κ₀*bump ‖x-w‖ ≤ f w * ‖x-w‖^γ := by
  by_cases hz : bump ‖x-w‖ = 0
  · rw [hz,mul_zero]
    exact mul_nonneg (hf.nonneg _) (by positivity)
  have hd := bump_pos hz
  have hn := norm_sub_norm_le w x
  rw [norm_sub_rev] at hn
  have hv := hw (by linarith [hd.2])
  have hh : (8:ℝ)⁻¹ ≤ ‖x-w‖^γ := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hγ.1
    have he : (2:ℝ)^(-3:ℝ) = (8:ℝ)⁻¹ := by norm_num [Real.rpow_neg]
    rw [he] at ht
    exact ht.trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hd.1) hd.2.le hγ.2)
  refine (mul_le_of_le_one_right hκ (bump_mem _).2).trans ?_
  exact (show κ₀ = 8*κ₀*(8:ℝ)⁻¹ by ring).trans_le
    (mul_le_mul hv hh (by positivity) (hf.nonneg _))

theorem far_price (hb : Charges b ν₀ G) (hf : Regular f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hx : Top X ψ f x) (hγ : γ = -2-2*ν₀)
    (hs : Separation K A L r) (hd : L*r ≤ ‖x-w‖)
    (hκ : 0 ≤ κ₀) (hw : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w) :
    r^ν₀*(f w * reaction b γ X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w) ≤
      (minorCost A L G r + wideCost G * A^(-ν₀)) * Z * weightedMass f x ν₀ w +
      slabCost G B * r^(3+ν₀) * (f w * fee γ (x,w)) := by
  have h₀ := floor_weight hf.basic (endpoint_soft ⟨hf.positive,hf.below⟩ hγ) hκ hx.inside hw
  have hi := minor_price hb hf.toSlice hp hc hx hγ hs.band hs.angle hs.gap hs.frozen hd hκ h₀
  have hd' := (mul_le_mul_of_nonneg_right (show 32 ≤ L by linarith [hs.distant])
    hp.radius.le).trans hd
  have hj := major_price hb hf hp hc hγ hs.short hd' hs.mid
  rw [split_reaction hb hγ hf.toSlice hp (A*r/‖x-w‖)]
  linarith only [hi,hj]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
