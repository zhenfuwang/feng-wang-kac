import FengWangKac.BoltzmannRightEndCriterion

/-! # Global continuation and time-uniform entropy chaos from right cone observations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open Appendix.Regularized Comparison CriticalBand.Single

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) :
    (∀ s > (0:ℝ), Small u s κ ν₀) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  obtain ⟨p⟩ := plan (show κ ∈ Ico (2:ℝ) 3 from
    ⟨hk,by linarith [S.soft.1,hb.exponent.1]⟩)
    (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,by linarith [S.soft.1]⟩)
  rw [← log_global p hl hf hb hg hd he hk]
  exact forall_congr' fun _ => forall_congr' fun ht =>
    (small_iff hl hb he hk ht).trans (slow_at p hl hb he hk ht).symm

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 < κ)
    (h : ∀ s > (0:ℝ), (∀ t ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Small u s κ ν₀) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨p⟩ := plan (show κ ∈ Ico (2:ℝ) 3 from
    ⟨hk.le,by linarith [S.soft.1,hb.exponent.1]⟩)
    (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,by linarith [S.soft.1]⟩)
  exact log_chaos p hl hf hb hg hd he hk fun s hs hh =>
    (slow_at p hl hb he hk.le hs).mpr ((h s hs hh).regular hl hb he hk.le hs)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
