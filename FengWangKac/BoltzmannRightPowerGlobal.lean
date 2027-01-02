import FengWangKac.BoltzmannRightPowerCriterion
import FengWangKac.BoltzmannRightEndGlobal

/-! # Global criteria on the critical potential line and time-uniform entropic chaos -/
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
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open Appendix.Regularized Comparison

theorem power_global (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hk : γ+ν₀ ≤ -2) (hq : q ∈ Ioo (0:ℝ) 1) :
    (∀ s > (0:ℝ), Test u s (-(γ+ν₀)+ν₀-ν₀*q) q) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  have hk' : 2 ≤ -(γ+ν₀) := by linarith
  rw [← RightEnd.global_iff hl hf hb hg hd rfl hk']
  exact forall_congr' fun _ => forall_congr' fun ht =>
    (criterion hl hb rfl hk' hq ht).trans (small_iff hl hb rfl hk' ht).symm

theorem power_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hk : γ+ν₀ < -2)
    (h : ∀ s > (0:ℝ), (∀ t ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      ∃ q ∈ Ioo (0:ℝ) 1, Test u s (-(γ+ν₀)+ν₀-ν₀*q) q) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  have hk' : 2 < -(γ+ν₀) := by linarith
  refine RightEnd.uniform_chaos hl hf hb hg hd rfl hk' fun s hs hh =>
    (small_iff hl hb rfl hk'.le hs).mpr ?_
  obtain ⟨q,hq,h'⟩ := h s hs hh
  exact (criterion hl hb rfl hk'.le hq hs).mp h'

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
