import FengWangKac.BoltzmannHSEbjLocal

/-! # The signed increment drift in a region with uniform local growth -/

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

def signedPrice (B M G α ν₀ L A r : ℝ) :=
  near_cost L G * amount M α ν₀ L r + farCost ν₀ B G L A r * allowance B M α ν₀

theorem signedPrice_nn (hs : Separation K A L r) (hB : 1 ≤ B) (hG : 1 ≤ G)
    (hM : 0 ≤ M) (hu : ν₀ < 1/2) (ha : 2+ν₀ < α) :
    0 ≤ signedPrice B M G α ν₀ L A r :=
  add_nonneg (mul_nonneg (near_nn hs.long hG)
    (amount_nn hM (by linarith) hs.long hs.positive))
    (mul_nonneg (farCost_nn hs.mid hs.long hG hB ν₀ r) (allowance_nn hB hM hu ha))

theorem signed_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hG : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P)
    (hZ : Cap f X r B Z) (hs : Separation K A L r) (hκ : 0 < κ₀)
    (hF : Floor f X κ₀) (hx : Top X (gap r h) f x) (hh : ‖h‖ ≤ r)
    (hg : ∀ v, ‖v‖ ≤ X+1 → BallGrowth f v 0 M α) (hM : 0 ≤ M) (ha : 2+ν₀ < α)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X (gap r h) f x + damping l ν₀ K κ₀ * tapered X (gap r h) f x ≤
      signedPrice B M G α ν₀ L A r * Z + localSource B M G α ν₀ * r^(3+ν₀) +
      excursion G ν₀ K κ₀ * (8/K) * tapered X (cone (8*K*r)) f x := by
  have hK := hs.band
  have hr := hs.positive
  have hB := blurCost_pos
  have hy := tapered_nn hf.basic (by positivity : 0 < 8*K*r) X x
  have hg' : BallGrowth f x r M α := fun R hR _ =>
    hg _ (by linarith [hx.inside]) R hR hR.le
  have hp := probe_gap hr hh
  have hn := partner_reaction hG hγ hf.toSlice hp hZ hM hg
    (by linarith [hf.below]) hs.long hx.inside hs.small hs.unit
  exact (restricted_drift hb hG hγ hf hp hZ hs hκ hF hx hg' hM ha hi hn
    (by positivity) (gap_offer hf.basic hr hK hh X x)).trans_eq
      (by unfold signedPrice localSource excursion; ring)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
