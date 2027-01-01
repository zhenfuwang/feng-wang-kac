import FengWangKac.BoltzmannPhysicalPeakExhaustion

/-! # Global two-time peak comparison driven by the physical potential alone -/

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
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}

theorem cooling_nn (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (p r : ℝ) :
    0 ≤ cooling (version S φ) p u r := by
  by_cases hr : r ∈ smoothTimes u
  · rw [cooling,indicator_of_mem hr]
    exact Real.rpow_nonneg (on_regular H hl hb hr).1.le _
  rw [cooling,indicator_of_notMem hr]

/-- The forcing and damping terms are ordinary time integrals on regular times.
There is no concentration measure, including when the singular set could have positive volume. -/
theorem comparison (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ s t, 0 < s → s ≤ t →
      IntervalIntegrable (cooling (version S φ) (ν₀*k-σ*k) u) volume s t ∧
      reciprocal (version S φ) (σ*k) s + σ*k/2*(∫ r in s..t, cooling (version S φ) (ν₀*k-σ*k) u r) ≤
        reciprocal (version S φ) (σ*k) t + G*(∫ r in s..t, cost i ν₀ S φ u r) := by
  obtain ⟨i,G,hG,hd⟩ := regular_interval H hl hb
  obtain ⟨_,_,hi⟩ := budget H hl hb i
  refine ⟨i,G,hG,fun s t hs hst => ?_⟩
  have he : Icc s t ⊆ Ioi 0 := fun _ hr => hs.trans_le hr.1
  have hc : ContinuousOn (cooling (version S φ) (ν₀*k-σ*k) u) (smoothTimes u) :=
    (power_cont H hl hb _).congr (fun r hr => indicator_of_mem hr _)
  refine exhaustive (FullRange.regular_open hb hl) hst ((continuous_power H hl hb H.p_pos).mono he)
    (fun r hr => nn H hl hb (he hr) _) (fun r hr hn => singular_zero H hl hb
      (by_contra fun hh => hn ⟨he hr,hh⟩) H.p_pos) hG
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hi _ _ hs.le hst).integrable)
    (cost_nonneg hl _ _) (half_pos H.p_pos) hc (cooling_nn H hl hb _)
    (fun a b _ hab _ he' => hd a b hab he') (fun r hr => indicator_of_notMem hr _)

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
