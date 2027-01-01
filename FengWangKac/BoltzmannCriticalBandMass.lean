import FengWangKac.BoltzmannCriticalBandTail

/-! # Ball and superlevel bounds at the critical trace exponent -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

/-- A uniform bound on the critical Morrey quotient at all radii. -/
structure Mass (f : Velocity → ℝ) (κ K : ℝ) : Prop where
  density : Density f
  bound : 1 ≤ K
  ball : ∀ r > (0:ℝ), ∀ x, (∫ v in closedBall x r, f v) ≤ K*r^κ

theorem Mass.pos (h : Mass f κ K) : 0 < K := zero_lt_one.trans_le h.bound

theorem Mass.cap (h : Mass f κ K) (hr : 0 < r) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ K*r^κ :=
  (CapMass.sample_ball h.density hr x).trans (h.ball _ hr x)

theorem Mass.localized (h : Mass f κ K) (ha : 0 < a) (hr : 0 < r)
    (hn : 1 ≤ n) (y : Velocity) :
    maximum n a r y f ≤ K*r^κ := by
  obtain ⟨x,hx⟩ := peak_exists h.density ha hr hn y
  rw [hx.eq]
  exact (focused_le h.density ha n r x y).trans (h.cap hr x)

theorem scaled_tail (hw : BalanceTail.Decay f P X)
    (he : (κ-3)*(1-P) = κ) (hδ : 0 < δ) (hr : 0 < r) :
    Superlevel.tail (δ*r^(κ-3)) f ≤ X*δ^(1-P)*r^κ := by
  refine (hw _ (show 0 < δ*r^(κ-3) by positivity)).trans_eq ?_
  rw [Real.mul_rpow hδ.le (by positivity),← Real.rpow_mul hr.le,he,mul_assoc]

theorem scaled_volume (hr : 0 < r) (κ δ : ℝ) :
    π*4/3*r^3*(δ*r^(κ-3)) = (π*4/3*δ)*r^κ := by
  rw [mul_mul_mul_comm,← Real.rpow_natCast,← Real.rpow_add hr]
  push_cast
  rw [add_sub_cancel]

theorem of_decay (hf : Density f) (hw : BalanceTail.Decay f P X)
    (he : (κ-3)*(1-P) = κ) :
    Mass f κ (max 1 (π*4/3+X)) := by
  refine ⟨hf,le_max_left _ _,fun r hr x => ?_⟩
  have h := scaled_tail hw he one_pos hr
  rw [Real.one_rpow,mul_one] at h
  refine (BalanceTail.ball hf (show 0 < 1*r^(κ-3) by positivity) hr x).trans ?_
  rw [scaled_volume hr,mul_one]
  refine (add_le_add le_rfl h).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
