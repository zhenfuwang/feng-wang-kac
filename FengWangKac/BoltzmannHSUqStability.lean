import FengWangKac.BoltzmannHSUqOutside

/-! # Weak–strong comparison on every closed interval of regularity -/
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
variable {κ Λ : ℝ} {E J₀ : Set ℝ}
namespace ClassicalOutside

theorem path (h : ClassicalOutside b γ u) (hs : s ≤ T)
    (he : Icc s T ⊆ smoothTimes u) :
    ∃ M ≥ (0:ℝ), Path b γ (translateTime u s) (T-s) M := by
  have h₀ : 0 < s := (he (left_mem_Icc.mpr hs)).1
  obtain ⟨M,hM,hm⟩ := h.decay _ isCompact_Icc he (2*4) (0+2)
  have hh (t) (ht : t ∈ Icc 0 (T-s)) (v) :
      HasDerivAt (fun r => translateTime u s r v) (softQ b γ (u (s+t)) v) t :=
    (h.equation _ (he (add_time ht)) v).comp_const_add s t
  refine ⟨M,hM,sub_nonneg.mpr hs,fun t ht => (hm _ (add_time ht)).second,
    fun t ht v => ((h.density _ (h₀.le.trans (add_time ht).1)).pos v).le,
    fun v t ht => (hh t ht v).continuousAt.continuousWithinAt,?_⟩
  intro v t ht
  have ht' := Ioo_subset_Icc_self ht
  unfold translateTime
  rw [collision_self _ _ (h.density (s+t) (h₀.le.trans (add_time ht').1))]
  exact hh t ht' v

/-- A fixed regular interval controls every viscosity solution of the same
equation, including solutions issued from different initial data. -/
theorem stability (h : ClassicalOutside b γ u) (hs : s ≤ T)
    (he : Icc s T ⊆ smoothTimes u) :
    ∃ P ≥ (0:ℝ), ∀ ⦃g : Velocity → ℝ⦄ ⦃S : Scheme b γ g⦄ ⦃φ u'⦄,
      S.Limit φ u' → ∀ t ∈ Icc s T,
        velocityL1 (u' t) (u t) ≤ velocityL1 (u' s) (u s)*exp (P*(t-s)) := by
  obtain ⟨M,hM,hm⟩ := h.path hs he
  have h₀ : 0 < s := (he (left_mem_Icc.mpr hs)).1
  refine ⟨mixedPrice b γ M,mixedPrice_nonneg _ _ hM,?_⟩
  intro g S φ u' hu t ht
  simpa only [translateTime,add_sub_cancel,add_zero] using hu.stability h₀.le hm
    (show t-s ∈ Icc 0 (T-s) from ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩)

theorem identical (h : ClassicalOutside b γ u) (hs : s ≤ T)
    (he : Icc s T ⊆ smoothTimes u) (hu : S.Limit φ u')
    (hi : u' s =ᵐ[volume] u s) : ∀ t ∈ Icc s T, u' t =ᵐ[volume] u t := by
  obtain ⟨M,_,hm⟩ := h.path hs he
  have h₀ : 0 < s := (he (left_mem_Icc.mpr hs)).1
  intro t ht
  have hc : u' s =ᵐ[volume] translateTime u s 0 := by simpa [translateTime] using hi
  simpa only [translateTime,add_sub_cancel] using hu.identification h₀.le hm hc
    (show t-s ∈ Icc 0 (T-s) from ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩)

end ClassicalOutside

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
