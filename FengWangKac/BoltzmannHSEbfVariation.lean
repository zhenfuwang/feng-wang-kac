import FengWangKac.BoltzmannHSEbeNear

/-! # Localized drift without a time-dependent pressure term -/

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

theorem restricted_reserve (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Regular f ν₀ X B P) (hp : Probe r ψ) (hZ : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 ≤ κ₀) (hF : Floor f X κ₀) (hx : Top X ψ f x)
    (hg : BallGrowth f x r C α) (hc : 0 ≤ C) (ha : 2+ν₀ < α)
    (hi : Integrable (Viscosity.difference f) (full b γ).law)
    (hn : r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w) ≤ N * Z) :
    r^ν₀ * (variation b γ X ψ f x - κ₀ * ∫ w, reserve b (K*r) X ψ f x w) ≤
      (N + farCost ν₀ B G L A r * allowance B C α ν₀) * Z +
        source G B * r^(3+ν₀) * allowance B C α ν₀ := by
  let F := fun w => f w * reaction b γ X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w
  have hi₁ := reaction_int hb hγ hf.toSlice hp x
  have hi₂ := (reserve_int hb hp hf.basic hs.radius X x).const_mul κ₀
  have hj : Integrable F := hi₁.sub hi₂
  have h₂ := restricted_far hb hγ hf hp hZ hs hκ hF hx hg hc ha
  have hh : (∫ w in closedBall x (L*r), F w) =
      ∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    unfold F
    rw [reserve_zero hs hw,mul_zero,sub_zero]
  rw [variation,reaction_formula hb hγ hf.toSlice hp x hi,← integral_const_mul,
    ← integral_sub hi₁ hi₂]
  change r^ν₀ * (∫ w, F w) ≤ _
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := L*r)) hj,hh,mul_add]
  exact (add_le_add hn h₂).trans_eq (by ring)

theorem restricted_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hG : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P) (hp : Probe r ψ)
    (hZ : Cap f X r B Z) (hs : Separation K A L r) (hκ : 0 < κ₀)
    (hF : Floor f X κ₀) (hx : Top X ψ f x)
    (hg : BallGrowth f x r C α) (hc : 0 ≤ C) (ha : 2+ν₀ < α)
    (hi : Integrable (Viscosity.difference f) (full b γ).law)
    (hn : r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w) ≤ N * Z)
    (hW : 0 ≤ W) (hw : Offer X K r W ψ f x) :
    r^ν₀ * variation b γ X ψ f x + damping l ν₀ K κ₀ * tapered X ψ f x ≤
      (N + farCost ν₀ B G L A r * allowance B C α ν₀) * Z +
        source G B * r^(3+ν₀) * allowance B C α ν₀ + κ₀*K^(-ν₀)*G*W := by
  have h₁ := restricted_reserve hG hγ hf hp hZ hs hκ.le hF hx hg hc ha hi hn
  have h₂ := mul_le_mul_of_nonneg_left (reserve_damping hb hG hf.basic hp hx hs hW hw) hκ.le
  unfold damping
  linarith only [h₁,h₂]

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
