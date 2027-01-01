import FengWangKac.BoltzmannUniformInteriorInduction
import FengWangKac.BoltzmannFullRangeSolution

/-! # Velocity seminorms controlled by the ceiling on any preceding strip -/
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
namespace UniformInterior

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {φ : ℕ → ℕ}

theorem strip (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (B : ℝ) (k i : ℕ) :
    ∃ K > (0:ℝ), ∀ j t, δ < t → CeilingOn (S.path j) (t-δ) t B →
      Shape k i K (S.path j t) := by
  obtain ⟨d,hd,hg,W,hw⟩ := uniform_window S hb hν
  obtain ⟨R,hR,hr⟩ := available S hb hd hg hw hδ.1 B (i+1) k
  have h₀ := zero_lt_one.trans_le hR
  refine ⟨(2^k+1)*R*(2^k)^i,by positivity,fun j t ht hh => ?_⟩
  have ht₀ := sub_pos.mpr ht
  have ht₁ : t-δ+δ ≤ t := by linarith
  have h := hr ht₀ ht₁ (by linarith [hδ.2]) j hh t (right_mem_Icc.mpr ht₁)
  have he := scheme_strip S ht₀ (hδ.1.trans ht).le j
  exact h.shape (fast_of_uniform he.1.estimates (right_mem_Icc.mpr (sub_le_self _ hδ.1.le)))

theorem late_family (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    ∃ T > (0:ℝ), ∃ N : ℕ, ∀ ψ : ℕ → ℕ, (∀ n, N ≤ ψ n) →
      RegularFamily (Ici T) (S.path ∘ ψ) := by
  obtain ⟨T,hT,B,hB,h⟩ := ApproximationHeight.late S hb hν
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨T+1,by positivity,N,fun ψ hψ k i => ?_⟩
  obtain ⟨K,hK,hk⟩ := strip S hb hν ⟨zero_lt_one,le_rfl⟩ B k i
  refine ⟨K,hK.le,fun n t ht => hk (ψ n) t ?_ (fun s hs => hN _ (hψ n) s ?_)⟩
  · exact lt_of_lt_of_le (by linarith : 1 < T+1) ht
  exact (le_sub_iff_add_le.mpr ht).trans hs.1

end UniformInterior
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
