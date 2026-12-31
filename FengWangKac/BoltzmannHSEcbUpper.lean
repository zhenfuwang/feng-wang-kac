import FengWangKac.BoltzmannHSEcaFrozen

/-! # One-sided probe estimate without a maximizing point -/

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

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
def segment (ν₀ G D A L r M δ : ℝ) :=
  near_cost L G * amount (quota M) 3 ν₀ L r * (quota M*r^3) +
    (freezingCost A G * (quota M*r^3) * r^δ * allowance M (2+ν₀+δ) +
      freeze A D ν₀ M δ r * allowance M (2+ν₀))

theorem upper (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀) (hv : ν₀ < δ)
    (hp : Probe r ψ) (hx : ‖x‖ ≤ X) :
    r^ν₀ * (∫ w, remainder b γ X K A L 0 r ψ f x w) ≤ segment ν₀ G D A L r M δ := by
  have hr := hp.radius
  have hc := hf.cap hr (by linarith [hs.short,hs.unit])
  have hi := remainder_int hg hγ hf.toSlice hp hs 0 x
  have h₁ := hf.kernel_expected hx (show 2+ν₀+δ ∈ Ioo (0:ℝ) 3 by
    constructor <;> linarith [hf.order.1,hf.order.2,hf.positive,hf.below])
  have h₂ := hf.kernel_expected hx (show 2+ν₀ ∈ Ioo (0:ℝ) 3 by
    constructor <;> linarith [hf.positive,hf.below])
  have h₃ := freezing_nn hs.mid hg.size
  have h₄ := freeze_nn hs.mid hb.upper_pos hv hf.nn hr
  have hz := hc.positive
  have hj := (h₁.scale (show 0 ≤ freezingCost A G * (quota M*r^3) * r^δ by
    exact mul_nonneg (mul_nonneg h₃ hz) (by positivity))).add (h₂.scale h₄)
  have hn := partner_reaction hg hγ hf.toSlice hp hc hf.quota_nn (fun _ hy => hf.growth hy)
    (by linarith [hf.below]) hs.long hx hs.small hs.unit
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := L*r)) hi,mul_add,segment]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) hn
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    exact remainder_near hs hw _ _ _ _ _ _
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.integrableOn.const_mul _)
    hj.integrable.integrableOn ?_).trans ((setIntegral_le_integral hj.integrable
      (ae_of_all _ fun w => add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg h₃ hz) (by positivity)) (kernel_nn hf.basic _ _ w))
        (mul_nonneg h₄ (kernel_nn hf.basic _ _ w)))).trans hj.le)
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm] at hw
  rw [remainder_far hg hγ hf.toSlice hp (lt_of_not_ge hw),zero_mul,sub_zero]
  have h₅ := accurate_compare hg hf.toSlice hp hc hγ hs (le_of_not_ge hw)
    (show δ ≤ 1 by linarith [hf.order.2])
  have h₆ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ r^ν₀))
      (hf.basic.nonneg w)).trans (frozen_bound hb hg hf hp hv hs hx (le_of_not_ge hw) hγ)
  linarith only [h₅,h₆]

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
