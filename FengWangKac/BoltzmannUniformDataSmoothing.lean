import FengWangKac.BoltzmannUniformDataThreshold

/-! # Common instantaneous smoothing on an interval of kinetic powers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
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
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

theorem cooling (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3)
    (hk : 0 < k₀) (hk' : 3*k₀ < P) (hw : exponent γ₀ P < ν₀*k₀) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ N₀ : ℝ, ∃ M > (0:ℝ),
      ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, γ ∈ Icc γ₀ γ₂ → LogSolution b γ u T c C a A L →
        moment (2*(n+6)) (u 0) ≤ N₀ → (∀ t ∈ Icc 0 T, Decay (u t) P X) →
        ∀ t ∈ Ioc 0 T, ∀ v, u t v ≤ max M ((ν₀*k₀/2*t)^(-(ν₀*k₀)⁻¹)) := by
  obtain ⟨n,hn⟩ := high h₀ h₂ hle hb hc hp hq hk hk' hw
  have hP : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₀+ν₀))
    (by linarith only [h₀.1,hb.exponent.1])
  have hq₀ : P*(3+γ₀) < 3 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hle]) hP.le).trans_lt hq
  obtain ⟨_,h⟩ := ThermalTail.range h₀ hb hc hp hq₀
  refine ⟨n,fun X hX N₀ => ?_⟩
  obtain ⟨J,hJ,hj⟩ := Uniform.from_cubic h₀ n (cube P X) N₀
  obtain ⟨M,hM,hm⟩ := hn X hX (|N₀|+J) (by positivity)
  refine ⟨M,hM,?_⟩
  intro γ T c C a A L u hγ' hu hN hd t ht v
  have hγ : VerySoft γ := ⟨h₀.1.trans_le hγ'.1,hγ'.2.trans h₂.2⟩
  have he := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hN
  have hj' := hj hb.folded ⟨hγ'.1,hγ.2⟩ hu he (fun r hr =>
    cubic (density (hu.slice _ hr)) h.high (hd r hr) (one_pos.trans_le hX))
  have hα := mul_pos hb.exponent.1 hk
  refine invert ((hu.slice _ (Ioc_subset_Icc_self ht)).density.pos v) hM hα ht.1
    (inverse (restrict_solution hu (Ioc_subset_Icc_self ht)) hb.folded hγ hα hM ht.1 ?_ v)
  intro r hr
  have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  have hz := (hj' _ hr').trans (add_le_add_right (hN.trans (le_abs_self _)) _)
  exact hm hγ' (hu.slice _ hr') (hd _ hr')
    (lower_moment (hu.slice _ hr') (by omega) hz (by omega))
    (lower_moment (hu.slice _ hr') (by omega) hz (by omega))

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
