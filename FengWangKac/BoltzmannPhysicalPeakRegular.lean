import FengWangKac.BoltzmannPhysicalPeakConvergence

/-! # Two-time comparison entirely in terms of the limiting density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

def cooling (v : ℝ → Velocity → ℝ) (e : ℝ) (u : ℝ → Velocity → ℝ) :=
  (smoothTimes u).indicator (fun r => height (v r)^e)

theorem regular_interval (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ s t, s ≤ t → Icc s t ⊆ smoothTimes u →
      reciprocal (version S φ) (σ*k) s + σ*k/2*(∫ r in s..t, cooling (version S φ) (ν₀*k-σ*k) u r) ≤
        reciprocal (version S φ) (σ*k) t + G*(∫ r in s..t, cost i ν₀ S φ u r) := by
  obtain ⟨i,G,hG,hd⟩ := approximate H hb S
  refine ⟨i,σ*k*G,mul_pos H.p_pos hG,fun s t hst he => ?_⟩
  have hs : 0 < s := (he (left_mem_Icc.mpr hst)).1
  have hc : γ+ν₀ ≤ -2 := by linarith [H.sum,H.positive]
  have h₁ := inverse_limit hl hb hc hs H.p_pos
  have h₂ := inverse_limit hl hb hc (hs.trans_le hst) H.p_pos
  have h₃ : (∫ r in s..t, cooling (version S φ) (ν₀*k-σ*k) u r) =
      ∫ r in s..t, height (version S φ r)^(ν₀*k-σ*k) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro r hr
    exact indicator_of_mem (he hr) _
  rw [h₃]
  exact le_of_tendsto_of_tendsto
    (h₁.add ((damping H hl hb hst he).const_mul (σ*k/2)))
    (h₂.add_const _) (approximate_interval H hl hb hd hst he)

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
