import FengWangKac.BoltzmannHSEbvGrazing

/-! # Improved compact signed drift at an endpoint Hölder contact -/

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
def budget (ν₀ G D B M δ ξ κ K A L r : ℝ) :=
  grazingAllowance ν₀ G A L r ξ M +
    (compactAllowance ν₀ G D L A M δ ξ κ r + remoteAllowance ν₀ G r B M) +
      κ*K^(-ν₀)*G*cost M δ K r

theorem drift (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hk : 0 < κ₀) (hF : Floor f X κ₀)
    (hx : Top X (gap r h) f x) (hh : ‖h‖ ≤ r)
    (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X (gap r h) f x + damping l ν₀ K κ₀ * tapered X (gap r h) f x ≤
      budget ν₀ G D B M δ ξ κ₀ K A L r := by
  have hr := hs.positive
  have hp := probe_gap hr hh
  have h₁ := remainder_bound hf hs hg hγ hk hF hp hx hξ hξ'
  rw [remainder_eq hg hγ hf.toSlice hp hs hi] at h₁
  have h₂ := masked_bound hf hs hb hg hγ hk hF hx.inside hh hξ hξ'
  have he : 7*K*r ≤ 4 := by linarith [hs.band_small]
  have hw := improved_offer hf.basic hf.local_data hf.nn hf.order.1.le hr hx.inside hs.band he hh
  have h₃ := mul_le_mul_of_nonneg_left (reserve_damping hb hg hf.basic hp hx hs
    (cost_nn hf.nn hs.band hr δ) hw) hk.le
  unfold budget damping
  linarith only [h₁,h₂,h₃]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
