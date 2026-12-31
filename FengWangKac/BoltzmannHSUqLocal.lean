import FengWangKac.BoltzmannHSUqPositive

/-! # The differential equation and joint smoothness on regular intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem time_derivative (S : Scheme b γ f) (φ : ℕ → ℕ) (n : ℕ) (ht : 0 < t)
    (v : Velocity) : HasDerivAt (fun r => S.path (φ n) r v) (rates S φ n t v) t := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) (t+1) (by positivity)
  have hs : t ∈ Icc 0 (t+1) := ⟨ht.le,le_of_lt (lt_add_one _)⟩
  rw [rates,op,collision_self _ _ (hu.slice _ hs).density]
  exact (time_within hu (S.first_law _).folded (S.kinetic _) hs v).hasDerivAt
    (Icc_mem_nhds ht (lt_add_one _))

theorem RegularFamily.agreement (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ici 0)
    (hu : S.Limit φ u) : EqOn (version S φ) (S.representative φ) I := by
  intro t ht
  funext v
  exact version_canonical S φ (hi ht) (h.pointwise hi hu _ ht v) hu.strict

theorem RegularFamily.values (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ici 0)
    (hu : S.Limit φ u) (t : ℝ) (ht : t ∈ I) (v : Velocity) :
    Tendsto (fun n => S.path (φ n) t v) atTop (𝓝 (version S φ t v)) := by
  rw [h.agreement hi hu ht]
  exact h.pointwise hi hu _ ht v

theorem RegularFamily.strong_version (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Icc 0 T)
    (hu : S.Limit φ u) : Strongly I (S.path ∘ φ) (version S φ) := by
  intro k d ε hε
  filter_upwards [h.convergence hi hu k d ε hε] with n hn t ht
  rw [h.agreement (fun _ ht => (hi ht).1) hu ht]
  exact hn t ht

theorem RegularFamily.strong_rates (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Icc 0 T)
    (hu : S.Limit φ u) :
    Strongly I (rates S φ) (op b γ (version S φ) (version S φ)) := by
  intro k d ε hε
  filter_upwards [h.collision hi hu k d ε hε] with n hn t ht
  unfold op
  rw [h.agreement (fun _ ht => (hi ht).1) hu ht]
  exact hn t ht

theorem RegularFamily.derivative (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ioc 0 T) (ho : IsOpen I)
    (hu : S.Limit φ u) (ht : t ∈ I) (v : Velocity) :
    HasDerivAt (fun r => version S φ r v) (op b γ (version S φ) (version S φ) t v) t := by
  have hi' := hi.trans Ioc_subset_Icc_self
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun n r => S.path (φ n) r v) ho
    ((h.strong_rates hi' hu).uniformly v)
    (Eventually.of_forall fun n s hs => time_derivative S φ n (hi hs).1 v)
    (fun s hs => h.values (fun _ ht => (hi' ht).1) hu _ hs v) ht

theorem RegularFamily.order (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ioc 0 T) (ho : IsOpen I)
    (hc : Convex ℝ I) (hu : S.Limit φ u) (n : ℕ) : Order I (version S φ) n :=
  equation (fun _ ht v => (h.derivative hi ho hu ht v).hasDerivWithinAt)
    (h.uniform (h.values (fun _ ht => (hi ht).1.le) hu)) hc S.base.folded S.soft n

theorem RegularFamily.smooth (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ioc 0 T) (ho : IsOpen I)
    (hc : Convex ℝ I) (hu : S.Limit φ u) :
    ContDiffOn ℝ ∞ (Function.uncurry (version S φ)) (I ×ˢ (univ : Set Velocity)) :=
  contDiffOn_infty.mpr fun n => (h.order hi ho hc hu (n+1)).smooth hc ho.uniqueDiffOn

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
