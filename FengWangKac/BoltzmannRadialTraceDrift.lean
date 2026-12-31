import FengWangKac.BoltzmannRadialTraceRates

/-! # Outward drift at a time with finite radial budget -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

theorem weighted_cost (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : γ+A = -2) (hd : ν₀ < δ)
    (hr : 0 < r) (ξ₁ : Velocity) :
    Expected (full b γ).law (RightPeak.mixed (u t) ξ₁ r A δ)
      ((r⁻¹)^A*escapeFactor b δ f*r^2) := by
  have hl' := mixed_bound hb hd hf (hl.density _ ht).measurable (info_nn f)
    (hardy_frequency hl ht (show A = -2-γ by linarith)) ξ₁ hr
  have hp := angleMoment_nonneg b δ
  have hm := info_nn f
  exact hl'.trans ((mul_le_mul_of_nonneg_left (average_ceiling hl ht hr ξ₁)
    (by positivity)).trans_eq (by unfold escapeFactor; ring))

theorem drift (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A)
    (he : ε ∈ Ioc (0:ℝ) (1/4)) (hL : 0 < L) (h : Far A P₂.δ ε L)
    (hn : 0 < n) (hx : budget S φ t < ⊤)
    (hr : 0 < r) (ξ₁ : Velocity) :
    -Backward.average (flux b γ (u t)) ξ₁ r ≤
      envelopePrice A ε l D L n * r^2 * (budget S φ t).toReal +
      tolerancePrice b f A P₂.δ ε L n*((r⁻¹)^A*r^2) := by
  have ha : γ+A = -2 := by linarith only [P₂.kinetic]
  have hd : ν₀ < A := by linarith only [P₂.angle,P₂.balance,P₂.theta_pos]
  have h₁ := weighted_cost hl ht hf hb ha P₂.angle hr ξ₁
  have h₂ := weighted_cost hl ht hf hb ha hd hr ξ₁
  have h₃ := large_bound hl ht hb hd ha he.1 he.2 hn (mul_pos hL hr) hx
  have hv := (h₁.scale he.1.le).add ((h₂.scale (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 4) he.1.le)).add (h₃.scale (by positivity : 0 ≤ (r⁻¹)^A)))
  rw [flux_eq]
  exact (flux_drop h he.1 P₂.pos P₂.sub.le hf hr P₂.delta.1 P₂.delta.2
    (hl.difference_integrable ht) hv.integrable).trans (hv.le.trans_eq
      (priced_identity ha hr hL b f P₂.δ ε l D _ n))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
