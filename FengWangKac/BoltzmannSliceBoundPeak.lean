import FengWangKac.BoltzmannSliceBoundLoss

/-! # Damping at a maximum uniformly in the viscosity index -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

open Morrey

theorem peak (ho : Dominates b b' Y) (hy : 0 < Y) (h : Cuts K B R U) (hγ : VerySoft γ)
    (hγ' : VerySoft γ') (hle : γ ≤ γ')
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun v => f v^3) B)
    (hκ : κ ≤ 3) (he : γ + κ = -ν₀)
    (hε : 0 < ε) (hp : 64*R*span R^3*ε ≤ d)
    (hc : 4*Y*(d*Morrey.price γ + Morrey.shells κ ν₀*ε) ≤ bandCost l 1 ν₀*damping R)
    (hs : 0 < s₀) (hl : ∀ t, 0 < t → t ≤ s₀ → Morrey.mass v t f ≤ ε/bracket v^6 * t^κ)
    (hr : 0 < r) (ha : span R * bracket v * r ≤ s₀) (hd : 2*r ≤ π/2)
    (hscale : f v*r^3 = d/bracket v^3*r^κ) :
    softQ b' γ' f v ≤ (2*((s₀/2)^γ+1)*Y)*f v := by
  have hx := bracket_pos v
  have hX := bracket_ge_one v
  have ht := lt_of_lt_of_le zero_lt_one (span_one h.radius)
  have hh := small hκ h.radius hX hε hp hr hscale (hl _ (by positivity) ha)
  have hd' := damping_pos h.radius
  have hv := hf.density.pos v
  have hq := Partial.collision ho hb hγ' hf hr hd
    (by positivity : 0 ≤ damping R * f v / bracket v^3)
    (fun _ hs => drift_bound h hγ' hs hf.density hf.continuous hm hk hB hr hh)
  have hi := SliceBound.loss_estimate hγ' hγ hle he hb.exponent.1 hf.density hf.continuous hs (by positivity) hl hr hm
  have hj := hi.trans (add_le_add le_rfl (add_le_add (compress hb.exponent.1 he hX hε hr hscale) le_rfl))
  rw [add_comm (1:ℝ),add_assoc _ ((s₀/2)^γ)] at hj
  exact absorb (hf.density.pos v) hx hy (by positivity) hc hj hq

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
