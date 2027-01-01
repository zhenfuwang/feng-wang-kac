import FengWangKac.BoltzmannSharpGapPacking

/-! # Vanishing critical packing and covering numbers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem Fine.count (hf : Fine E₀ θ T) (hT : 0 ≤ T) (ha : 0 < a)
    (hl : E₀ ⊆ Icc a T) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ F : Finset ℝ, Spaced r F →
      (∀ x ∈ F, x ∈ E₀) → F.card*r^θ ≤ ε := by
  obtain ⟨d,hd,h⟩ := hf.packing hT hε
  refine ⟨min d a,lt_min hd ha,fun r hr F hs hx => ?_⟩
  have hu : Separated F (fun x => x-r) := by
    intro x h₁ y h₂ hxy
    have ht := hs y h₂ x h₁ hxy.ne'
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)] at ht
    linarith only [ht,hr.1]
  have hh := h F _ hu (fun x h₁ => by
    obtain ⟨hx',hx''⟩ := hl (hx x h₁)
    obtain ⟨h₂,h₃⟩ := le_min_iff.mp hr.2
    exact ⟨sub_nonneg.mpr (h₃.trans hx'),sub_lt_self _ hr.1,hx'',hx x h₁,
      by simpa only [sub_sub_cancel] using h₂⟩)
  simpa only [sub_sub_cancel,Finset.sum_const,nsmul_eq_mul] using hh

theorem Fine.covers (hf : Fine E₀ θ T) (hT : 0 ≤ T) (ha : 0 < a)
    (hl : E₀ ⊆ Icc a T) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∃ F : Finset ℝ,
      F.card*r^θ ≤ ε ∧ E₀ ⊆ ⋃ x : F, Metric.ball (x:ℝ) (3*r) := by
  obtain ⟨d,hd,h⟩ := hf.count hT ha hl hε
  exact ⟨d,hd,fun r hr => net_of_packing hr.1 (h r hr)⟩

/-- The normalized number of balls tends to zero at σ/ν itself. -/
theorem covers (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∃ F : Finset ℝ,
      F.card*r^(σ/ν₀) ≤ ε ∧ singular u ⊆ ⋃ x : F, Metric.ball (x:ℝ) (3*r) := by
  obtain ⟨T,hT,a,ha,hl,hf⟩ := location H hb h
  exact hf.covers hT.le ha hl hε

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
