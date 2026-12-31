import FengWangKac.BoltzmannHSEwInduction

/-! # Uniform interior smoothing from a local bound on the approximation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
/-- A bounded approximation on a positive strip is rapidly decreasing and smooth
on every strictly later strip, with bounds independent of both the angular
viscosity and the regularization of the speed exponent. No uniform estimates
of derivatives or Gaussian upper bounds on the starting slice are required. -/
theorem interior (S : Scheme b γ f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (ha : 0 < a) (hτ : a < τ) (hT : τ ≤ T) (M : ℝ) (k i : ℕ) :
    ∃ K > (0:ℝ), ∀ n, (∀ t ∈ Icc a T, ∀ v, S.path n t v ≤ M) →
      ∀ t ∈ Icc τ T, Shape k i K (S.path n t) := by
  obtain ⟨d,hd,hg,W,hw⟩ := uniform_window S hb hν
  obtain ⟨R,hR,hr⟩ := ready_induction S hd hg hw ha hτ hT M (i+1) k
  have h₀ := zero_lt_one.trans_le hR
  have h₁ := (ha.trans hτ).le.trans hT
  refine ⟨(2^k+1)*R*(2^k)^i,by positivity,fun n hn t ht => ?_⟩
  exact (hr n hn t ht).shape
    (fast_of_uniform (scheme_strip S ha h₁ n).1.estimates (Icc_subset_Icc_left hτ.le ht))

theorem interior_jet (S : Scheme b γ f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (ha : 0 < a) (hτ : a < τ) (hT : τ ≤ T) (M : ℝ) (k i : ℕ) :
    ∃ K > (0:ℝ), ∀ n, (∀ t ∈ Icc a T, ∀ v, S.path n t v ≤ M) →
      ∀ t ∈ Icc τ T, Jet k i (S.path n t) K := by
  obtain ⟨K,hK,h⟩ := interior S hb hν ha hτ hT M k (i+1)
  exact ⟨K,hK,fun n hn t ht => (h n hn t ht).jet⟩


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
