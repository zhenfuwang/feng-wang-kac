import FengWangKac.BoltzmannHSEbfOffer

/-! # The differential inequality used for forward propagation -/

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

def localPrice (B C G α ν₀ L A r : ℝ) :=
  nearCost B C G L α ν₀ r + farCost ν₀ B G L A r * allowance B C α ν₀

def localSource (B C G α ν₀ : ℝ) :=
  source G B * allowance B C α ν₀

theorem allowance_nn (hB : 1 ≤ B) (hc : 0 ≤ C) (hu : ν₀ < 1/2)
    (ha : 2+ν₀ < α) : 0 ≤ allowance B C α ν₀ := by
  have h₁ := invCost_nn hc ha
  have h₂ := invCost_nn (zero_le_one.trans hB) (show 1+2*ν₀ < 2 by linarith)
  unfold allowance
  positivity

theorem localPrice_nn (hs : Separation K A L r) (hB : 1 ≤ B) (hG : 1 ≤ G)
    (hc : 0 ≤ C) (hu : ν₀ < 1/2) (ha : 2+ν₀ < α) :
    0 ≤ localPrice B C G α ν₀ L A r := by
  have hL := hs.long
  have hr := hs.positive
  have hi := invCost_nn (zero_le_one.trans hB) (show 2*ν₀ < 2 by linarith)
  have hj := farCost_nn hs.mid hs.long hG hB ν₀ r
  have hh := allowance_nn hB hc hu ha
  unfold localPrice nearCost boxCost crossCost
  positivity

theorem smooth_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hG : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P)
    (hZ : Cap f X r B Z) (hs : Separation K A L r) (hκ : 0 < κ₀)
    (hF : Floor f X κ₀) (hx : Top X (smooth r) f x)
    (hg : BallGrowth f x r C α) (hc : 0 ≤ C) (ha : 2+ν₀ < α)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X (smooth r) f x + damping l ν₀ K κ₀ * tapered X (smooth r) f x ≤
      localPrice B C G α ν₀ L A r * Z + localSource B C G α ν₀ * r^(3+ν₀) +
      4 * excursion G ν₀ K κ₀ * tapered X (cone (8*K*r)) f x := by
  have hK := hs.band
  have hr := hs.positive
  have hB := blurCost_pos
  have hh := tapered_nn hf.basic (by positivity : 0 < 8*K*r) X x
  exact (restricted_drift hb hG hγ hf (smooth_probe hr) hZ hs hκ hF hx hg hc ha hi
    (restricted_near hG hγ hf.toSlice hZ hs hg hc)
    (by positivity) (offer_smooth hf.basic hr hK X x)).trans_eq
      (by unfold localPrice localSource excursion; ring)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
