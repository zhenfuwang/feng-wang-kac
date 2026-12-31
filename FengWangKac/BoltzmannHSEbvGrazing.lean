import FengWangKac.BoltzmannHSEbvResponse

/-! # Simultaneous control of the near and grazing remainders -/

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
def grazingAllowance (ν₀ G A L r ξ M : ℝ) :=
  near_cost L G * amount (quota M) 3 ν₀ L r * (quota M*r^3) +
    minorAllowance A G r (quota M*r^3) ν₀ ξ M

theorem remainder_bound (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hk : 0 < κ₀) (hF : Floor f X κ₀) (hp : Probe r ψ)
    (hx : Top X ψ f x) (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀) :
    r^ν₀ * (∫ w, remainder b γ X K A L κ₀ r ψ f x w) ≤ grazingAllowance ν₀ G A L r ξ M := by
  have hr := hp.radius
  have hc := hf.cap hr (by linarith [hs.short,hs.unit])
  have hi := remainder_int hg hγ hf.toSlice hp hs κ₀ x
  have hj := minorCharge_expected hs hf hg.size hc.positive hx.inside hξ hξ'
  have hn := partner_reaction hg hγ hf.toSlice hp hc hf.quota_nn (fun _ hy => hf.growth hy)
    (by linarith [hf.below]) hs.long hx.inside hs.small hs.unit
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := L*r)) hi,mul_add]
  unfold grazingAllowance
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) hn
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    exact remainder_near hs hw _ _ _ _ _ _
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.integrableOn.const_mul _)
    hj.integrable.integrableOn ?_).trans ((setIntegral_le_integral hj.integrable
      (ae_of_all _ (minorCharge_nn hs hf.basic hg.size hc.positive x · ν₀ ξ))).trans hj.le)
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,ae_restrict_of_ae hF] with w hw h₀
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm] at hw
  rw [remainder_far hg hγ hf.toSlice hp (lt_of_not_ge hw)]
  exact precise_minor hg hf.toSlice hp hc (hf.raw hr) hx hγ hs (le_of_not_ge hw)
    hk.le h₀ (by linarith [hf.positive])

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
