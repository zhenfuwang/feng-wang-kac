import FengWangKac.BoltzmannHSEwReady

/-! # The uniform contact principle along the approximation scheme -/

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
def supplyCap (f : Velocity → ℝ) := |1 + Fisher.information f|

theorem supplies (S : Scheme b γ f) (j : ℕ) (ht : 0 ≤ t) :
    TranslationBound (S.path j t) (supplyCap f) :=
  fun z => (S.translates j ht z).trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) (norm_nonneg _))

theorem scheme_strip (S : Scheme b γ f) (ha : 0 < a) (hT : 0 ≤ T) (j : ℕ) :
    Stable (Icc a T) (S.path j) ∧
      Evolves (Icc a T) (S.path j) (Spacetime.op (S.law j) (Viscosity.exponent γ j) (S.path j) (S.path j)) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular j T hT
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular j
  refine ⟨(on_strip hu (S.kinetic j) hb ha 0).stable,fun t ht v => ?_⟩
  have ht' := Icc_subset_Icc_left ha.le ht
  rw [Spacetime.op,collision_self (S.law j) (Viscosity.exponent γ j) (hu.slice t ht').density]
  exact (Continuation.time_within hu hb.folded (S.kinetic j) ht' v).mono (Icc_subset_Icc_left ha.le)

theorem scheme_dissipates (S : Scheme b γ f) (ha : 0 < a) (hT : 0 ≤ T) (j : ℕ)
    (hc : 0 < c) (hA : 0 < A)
    (hl : ∀ t ∈ Icc 0 T, ∀ v, bell c A v ≤ S.path j t v)
    (hd : Margin d) (hg : 18*d ≤ 3+γ) (hk : Deep d k₀) (hw : Window (S.law j) d W)
    (hs : ∀ t ∈ Icc a T, Supply n k₀ d M (S.path j t)) :
    Dissipates (Icc a T) (S.path j)
      (Spacetime.op (S.law j) (Viscosity.exponent γ j) (S.path j) (S.path j))
      n d (threshold n k₀ (bundle k₀ M) W M (supplyCap f) γ c A d) := by
  intro t ht xs hxs hL Z hz hr htop h ξ v hm
  have ht' := Icc_subset_Icc_left ha.le ht
  have hp := S.positive j ht'.1
  obtain ⟨_,C,a',_,_,h₁⟩ := S.slice j ht'.1
  have h₂ : TwoGaussians (S.path j t) c C a' A :=
    ⟨hc,h₁.bounds.upper_pos,h₁.bounds.decay,hA,hl t ht',h₁.bounds.upper⟩
  have h₃ : Background (S.path j t) M :=
    ⟨h₁.continuous,fun v => (hp.pos v).le,
      fun v => (le_abs_self _).trans ((hs t ht).bound v),⟨hp.integrable,hp.mass.le⟩⟩
  have hf := fast_of_uniform (scheme_strip S ha hT j).1.estimates ht
  exact drift (hs t ht) hf (S.kinetic j) S.soft (Viscosity.exponent_range S.below j).1.le
    (S.first_law j).folded hd hg hk hw hz hr hxs hL hp (supplies S j ht'.1)
    (abs_nonneg _) h₂ h₃ htop hm


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
