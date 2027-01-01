import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import FengWangKac.BoltzmannPeakAbsoluteResidual
import FengWangKac.BoltzmannPeakAbsoluteSpend

/-! # A sufficient criterion for absolute continuity across arbitrary zero sets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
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
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

theorem split_dist (x y δ : ℝ) :
    dist x y ≤ dist (min x δ) (min y δ)+dist (max x δ) (max y δ) := by
  have he := dist_add_add_le (min x δ) (max x δ) (min y δ) (max y δ)
  rwa [min_add_max,min_add_max,dist_add_right] at he

theorem absolute (hc : ContinuousOn F (Ioi 0)) (hs : 0 < s) (hst : s ≤ t)
    (hg : 0 < G) (hb : ∀ r, 0 ≤ B₀ r) (hi : IntegrableOn B₀ (Ioc s t))
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → F a ≤ F b + G*(∫ r in a..b, B₀ r))
    (hn : 0 ≤ F s) (hz : ∀ r ∈ Ioc s t, B₀ r = 0 ∨ 0 < F r)
    (hl : ∀ δ > (0:ℝ), ∃ K : ℝ≥0, LipschitzOnWith K (fun r => max (F r) δ) (Icc s t)) :
    AbsolutelyContinuousOnInterval F s t := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := spend hc hst G hb hi hz (half_pos hε)
  obtain ⟨K,hK⟩ := hl δ hδ
  rw [← uIcc_of_le hst] at hK
  have hU := absolutelyContinuousOnInterval_iff _ _ _ |>.mp hK.absolutelyContinuousOnInterval
  obtain ⟨d,hd,hd'⟩ := hU (ε/2) (half_pos hε)
  refine ⟨d,hd,fun E he he' => ?_⟩
  have h₁ := hd' E he he'
  have h₂ := he.1
  rw [uIcc_of_le hst] at h₂
  have h₃ := residual hc hs hst hg hb hi h hδ hn h₂ he.2
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range E.1) =>
    split_dist (F (E.2 i).1) (F (E.2 i).2) δ)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  exact (add_lt_add (h₃.trans_lt hh) h₁).trans_eq (add_halves ε)

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
