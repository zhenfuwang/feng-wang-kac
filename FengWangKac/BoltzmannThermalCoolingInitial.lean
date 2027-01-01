import FengWangKac.BoltzmannThermalCoolingCeiling

/-! # Smoothing on a common classical interval for general initial data -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem bound (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3)
    (hα : 1-P*(1+γ/3) < α) (hu : 3*α < ν₀*P) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ N₀ : ℝ, ∃ M > (0:ℝ),
      ∀ ⦃T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, LogSolution b γ u T c C a A L →
        moment (2*(n+6)) (u 0) ≤ N₀ → (∀ t ∈ Icc 0 T, Decay (u t) P X) →
        ∀ t ∈ Ioc 0 T, ∀ v, u t v ≤ max M ((α/2*t)^(-α⁻¹)) := by
  obtain ⟨_,h⟩ := ThermalTail.range hγ hb hc hp hq
  have hz := hb.exponent.1
  have ha := h.below.trans hα
  have hr : 3*(α/ν₀) < P := by
    rw [← mul_div_assoc,div_lt_iff₀ hz,mul_comm P]
    exact hu
  have he : ν₀*(α/ν₀) = α := mul_div_cancel₀ _ hz.ne'
  have hh := ceiling hγ hb hc hp hq (div_pos ha hz) hr (by rw [he]; exact hα)
  rwa [he] at hh

theorem moment_below (hf : LogSlice f c C a A L)
    (hm : moment (2*(n+6)) f ≤ N₀) (hi : i ≤ n) :
    moment (2*(i+6)) f ≤ N₀ :=
  (Uniform.moment_le hf (by omega : 0 < 2*(n+6)) (by omega : 2*(i+6) ≤ 2*(n+6))).trans hm

/-- The same positive interval and ceiling work for all prescribed weak distribution and
moment bounds. The initial peak and the Gaussian constants may be arbitrarily large. -/
theorem initial (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3)
    (hα : 1-P*(1+γ/3) < α) (hu : 3*α < ν₀*P) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ T > (0:ℝ),
      ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ →
        ∃ q c C' a' A L', q 0 = f ∧ LogSolution b γ q T c C' a' A L' ∧
          (∀ t ∈ Icc 0 T, Decay (q t) P X) ∧
          ∀ t ∈ Ioc 0 T, ∀ v, q t v ≤ max M ((α/2*t)^(-α⁻¹)) := by
  obtain ⟨n,hn⟩ := ThermalTail.common_time hγ hb hc hp hq
  obtain ⟨i,hi⟩ := bound hγ hb hc hp hq hα hu
  refine ⟨max n i,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,T,hT,hh⟩ := hn W₀ N₀
  obtain ⟨M,hM,hb'⟩ := hi X hX N₀
  refine ⟨X,hX,M,hM,T,hT,?_⟩
  intro Λ C a L f hf hg hd hw hm
  obtain ⟨q,c,C',a',A,L',he,hs,hD⟩ := hh hf hg hd hw
    (moment_below hf.slice hm (le_max_left _ _))
  exact ⟨q,c,C',a',A,L',he,hs,hD,hb' hs
    (by rw [he]; exact moment_below hf.slice hm (le_max_right _ _)) hD⟩

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
