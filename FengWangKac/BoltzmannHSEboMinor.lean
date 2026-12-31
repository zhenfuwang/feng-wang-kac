import FengWangKac.BoltzmannHSEboKernel

/-! # Sharper integration envelopes for the grazing term -/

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


namespace Bootstrap
def minorCharge (A G r Z ν₀ ξ : ℝ) (f : Velocity → ℝ) (x w : Velocity) :=
  freezingCost A G * Z * r^ξ * kernel f x (2+ν₀+ξ) w +
    taper A G * r * Z * kernel f x (2+ν₀) w

def minorAllowance (A G r Z ν₀ ξ M : ℝ) :=
  freezingCost A G * Z * r^ξ * allowance M (2+ν₀+ξ) +
    taper A G * r * Z * allowance M (2+ν₀)

theorem minorCharge_nn (hs : Separation K A L r) (hf : Density f)
    (hG : 1 ≤ G) (hZ : 0 ≤ Z) (x w : Velocity) (ν₀ ξ : ℝ) :
    0 ≤ minorCharge A G r Z ν₀ ξ f x w := by
  have ht := taper_nn hs.mid hG
  have hg := freezing_nn hs.mid hG
  have hr := hs.positive
  exact add_nonneg (mul_nonneg (by positivity) (kernel_nn hf _ _ _))
    (mul_nonneg (by positivity) (kernel_nn hf _ _ _))

theorem minorCharge_expected (hs : Separation K A L r)
    (hf : Stock f ν₀ X B P M δ) (hG : 1 ≤ G) (hZ : 0 ≤ Z) (hx : ‖x‖ ≤ X)
    (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀) :
    Expected volume (minorCharge A G r Z ν₀ ξ f x) (minorAllowance A G r Z ν₀ ξ M) := by
  have ht := taper_nn hs.mid hG
  have hg := freezing_nn hs.mid hG
  have hr := hs.positive
  have hv := hf.positive
  exact ((hf.kernel_expected hx (show 2+ν₀+ξ ∈ Ioo (0:ℝ) 3 by
    constructor <;> linarith)).scale (show 0 ≤ freezingCost A G * Z * r^ξ by positivity)).add
    ((hf.kernel_expected hx (show 2+ν₀ ∈ Ioo (0:ℝ) 3 by constructor <;> linarith)).scale
      (show 0 ≤ taper A G * r * Z by positivity))

theorem accurate_compare (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hγ : γ = -2-2*ν₀)
    (hs : Separation K A L r) (hd : L*r ≤ ‖x-w‖) (hξ : ξ ≤ 1) :
    f w * (r^ν₀*(partialRate (minor b (A*r/‖x-w‖)) γ X ψ f x w -
      fixedRate b γ (A*r/‖x-w‖) X ψ f x w)) ≤
      freezingCost A G * Z * r^ξ * kernel f x (2+ν₀+ξ) w := by
  have hr := hp.radius
  have hl := (le_mul_of_one_le_left hr.le hs.long).trans hd
  have h₁ := comparison_price hb hf hp hc hγ hs.mid
    ((le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_right hs.gap hr.le).trans hd))
    hs.frozen (show ‖x-w‖/r*r ≤ ‖x-w‖ by rw [div_mul_cancel₀ _ hr.ne'])
  refine (mul_le_mul_of_nonneg_left h₁ (hf.basic.nonneg _)).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left (kernel_width hf.basic hr hl hξ (2+ν₀))
    (mul_nonneg (freezing_nn hs.mid hb.size) hc.positive)
  rw [mul_assoc (freezingCost _ _ * _)]
  refine le_trans (le_of_eq ?_) h₂
  rw [kernel,norm_sub_rev w x,div_div_eq_mul_div]
  ring

theorem precise_minor (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hy : Raw f X r Z)
    (hx : Top X ψ f x) (hγ : γ = -2-2*ν₀) (hs : Separation K A L r)
    (hd : L*r ≤ ‖x-w‖) (hκ : 0 ≤ κ₀) (hw : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w)
    (hξ : ξ ≤ 1) :
    r^ν₀ * (f w * partialRate (minor b (A*r/‖x-w‖)) γ X ψ f x w -
      κ₀ * reserve b (K*r) X ψ f x w) ≤ minorCharge A G r Z ν₀ ξ f x w := by
  have h₀ := floor_weight hf.basic (endpoint_soft ⟨hf.positive,hf.below⟩ hγ) hκ hx.inside hw
  have h₁ := accurate_compare hb hf hp hc hγ hs hd hξ
  have hd' := (mul_pos (zero_lt_one.trans_le hs.long) hp.radius).trans_le hd
  have hu : A*r ≤ 1 := by linarith [hs.frozen,hs.unit]
  have h₂ := frozen_price hb hf hp hy hc.positive hx hγ hs.band hs.angle hu hd' hκ h₀
  change _ ≤ _ * kernel f x (2+ν₀) w at h₂
  unfold minorCharge
  linarith only [h₁,h₂]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
