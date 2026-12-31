import FengWangKac.BoltzmannRightPeakSelect

/-! # A large persistent average contradicts a short weak tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem exclude (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : 0 < r) (hx : X ∈ Ioc (0:ℝ) 1) (hc : π*4/3 ≤ C)
    (hK : 0 < K) (hε : ε ≤ K) (hε' : ε < small^A*K)
    (hT : t+K*(r/X)^A ≤ T)
    (hw : Local u P₂ ξ₁ r X C t (t+K*(r/X)^A))
    (h₀ : X*r^2 ≤ Backward.average (u t) ξ₁ r)
    (h₁ : relativeCost b C P₂ * K * X^(P₂.q-A) ≤ 1/4) : False := by
  have hp := hx.1
  obtain ⟨τ,hτ,hh⟩ := h.select P₂.pos small_pos (div_pos hr hp) hK hε' ht hT
  have hi : Icc t τ ⊆ Icc t (t+K*(r/X)^A) := Icc_subset_Icc_right hτ.2
  have hl' : Local u P₂ ξ₁ r X C t τ :=
    ⟨fun _ hy => hw.mass _ (hi hy),fun _ hy => hw.size _ (hi hy)⟩
  have hd := drop hl hf P₂ hb h hs ht hτ.1.le (hτ.2.trans hT) hr hx hc hK hε
    (by linarith only [hτ.2]) hl'
  have h₂ := sample (hl.density τ ((hs.trans ht).trans hτ.1.le)) hr hp hh ξ₁
  have h₃ : 0 < X*r^2 := by positivity
  linarith only [h₀,h₂,h₃,hd,mul_le_mul_of_nonneg_right h₁ h₃.le]

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
