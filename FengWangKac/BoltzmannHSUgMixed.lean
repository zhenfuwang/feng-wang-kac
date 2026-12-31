import FengWangKac.BoltzmannHSUgJoint

/-! # Joint differentiability to every order on positive time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem Order.differentiable (h : Order I u (n+1)) (hi : Convex ℝ I) :
    DifferentiableOn ℝ (Function.uncurry u) (I ×ˢ (univ : Set Velocity)) := by
  obtain ⟨hu,u',he,hh⟩ := h
  exact fun z hz => (he.joint hi hu hh.stable hz.1 z.2).differentiableWithinAt

theorem Order.smooth (h : Order I u (n+1)) (hi : Convex ℝ I) (hd : UniqueDiffOn ℝ I) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (Function.uncurry u) (I ×ˢ (univ : Set Velocity)) := by
  have hD := hd.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set Velocity))
  induction n generalizing u with
  | zero => exact contDiffOn_zero.mpr (h.differentiable hi).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_apply hD]
    refine ⟨h.differentiable hi,by simp,?_⟩
    rintro ⟨r,x⟩
    let p := 1+‖x‖
    obtain ⟨ξ,hξ,hx⟩ := unit_step (show 0 < p by unfold p; positivity)
      (show ‖x‖ ≤ p from le_add_of_nonneg_left zero_le_one)
    have hs := ih (h.lower.spatial hi hξ)
    obtain ⟨hu,u',he,hh⟩ := h
    refine ((ContDiffOn.const_smul r (ih hh)).add (ContDiffOn.const_smul p hs)).congr ?_
    rintro ⟨t,v⟩ ht
    rw [(he.joint hi hu hh.stable ht.1 v).fderivWithin (hD _ ht)]
    change r • u' t v + fderiv ℝ (u t) v x = r • u' t v + p • fderiv ℝ (u t) v ξ
    rw [hx,map_smul]

theorem on_strip (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hτ : 0 < τ) (n : ℕ) :
    Order (Icc τ T) u n := by
  have hd : Evolves (Icc τ T) u (op b γ u u) := by
    intro t ht v
    have ht' := Icc_subset_Icc_left hτ.le ht
    rw [op,collision_self b γ (hu.slice t ht').density]
    exact (Continuation.time_within hu hb.folded hγ ht' v).mono (Icc_subset_Icc_left hτ.le)
  refine equation hd ?_ (convex_Icc _ _) hb.folded hγ _
  intro k d
  obtain ⟨M,hM,hm⟩ := rapid hu hγ hb k d hτ
  exact ⟨_,show 0 ≤ M*(2^k)^d by positivity,fun t ht => of_jet (hm t ht)⟩

theorem mixed (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hτ : 0 < τ) (ht : τ < T) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc τ T ×ˢ (univ : Set Velocity)) :=
  contDiffOn_infty.mpr fun n =>
    (on_strip hu hγ hb hτ (n+1)).smooth (convex_Icc _ _) (uniqueDiffOn_Icc ht)

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
