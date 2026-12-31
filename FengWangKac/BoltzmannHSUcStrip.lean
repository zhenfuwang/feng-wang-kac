import FengWangKac.BoltzmannHSUcCollision
import FengWangKac.BoltzmannContinuationTime

/-! # Endpoint time derivatives and mixed quotients on translated strips -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

structure Strip (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T M C a : ℝ) : Prop where
  time : 0 ≤ T
  joint : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity))
  data : ∀ t ∈ Icc 0 T, Data (u t) M C a
  equation : ∀ t ∈ Icc 0 T, ∀ v, HasDerivWithinAt (fun r => u r v)
    (Decay.collision (full b γ) (u t) (u t) v) (Icc 0 T) t

theorem strip (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ) (hb : b.Folded) :
    ∃ M > 0, Strip b γ u T M (2*mixedCost C a L) (a/8) := by
  obtain ⟨M,hM,hi⟩ := data C a L
  refine ⟨M,hM,hu.time,Continuation.joint hu,fun t ht => hi (hu.slice t ht),?_⟩
  intro t ht v
  rw [collision_self b γ (hu.slice t ht).density]
  exact Continuation.time_within hu hb hγ ht v

theorem Strip.shift (hu : Strip b γ u T M C a)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t ≤ T) :
    Strip b γ (fun r => u (s+r)) t M C a := by
  have hm (r) (hr : r ∈ Icc 0 t) : s+r ∈ Icc 0 T :=
    ⟨add_nonneg hs hr.1,(add_le_add_left hr.2 s).trans he⟩
  refine ⟨ht,hu.joint.comp (f := fun x : ℝ × Velocity => (s+x.1,x.2))
    (by fun_prop) (fun x hx => ⟨hm _ hx.1,mem_univ _⟩),
    fun r hr => hu.data _ (hm r hr),?_⟩
  intro r hr v
  have hd : HasDerivWithinAt (fun z : ℝ => s+z) 1 (Icc 0 t) r :=
    ((hasDerivAt_id' r).const_add s).hasDerivWithinAt
  simpa only [mul_one,Function.comp_apply] using (hu.equation _ (hm r hr) v).comp r hd
    (show MapsTo (fun z : ℝ => s+z) (Icc 0 t) (Icc 0 T) from fun z hz => hm z hz)

def Joint (u : ℝ → Velocity → ℝ) (T : ℝ) :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity))

theorem Joint.diff (h : Joint u T) (ξ : Velocity) (p : ℝ) :
    Joint (fun t => ClassicalUpgrade.diff ξ p (u t)) T := by
  unfold Joint at h
  have hc := ContinuousOn.comp h (f := fun x : ℝ × Velocity => (x.1,x.2+p • ξ))
    (by fun_prop)
    (show MapsTo (fun x : ℝ × Velocity => (x.1,x.2+p • ξ))
      (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T ×ˢ (univ : Set Velocity)) from
      fun x hx => ⟨hx.1,mem_univ _⟩)
  exact (hc.sub h).div_const _

theorem Strip.gap_joint (hu : Strip b γ u T M C a) (ξ η : Velocity) (p q p' q' : ℝ) :
    Joint (fun t => gap ξ η p q p' q' (u t)) T := by
  have hh : Joint u T := hu.joint
  exact ContinuousOn.sub ((hh.diff η q).diff ξ p) ((hh.diff η q').diff ξ p')

theorem derivative_diff (hu : ∀ v, HasDerivWithinAt (fun r => u r v) (f v) (Icc 0 T) t)
    (ξ : Velocity) (p : ℝ) (v : Velocity) :
    HasDerivWithinAt (fun r => diff ξ p (u r) v) (diff ξ p f v) (Icc 0 T) t :=
  ((hu (v+p • ξ)).sub (hu v)).div_const _

theorem Strip.gap_derivative (hu : Strip b γ u T M C a) (ht : t ∈ Icc 0 T)
    (ξ η : Velocity) (p q p' q' : ℝ) (v : Velocity) :
    HasDerivWithinAt (fun r => gap ξ η p q p' q' (u r) v)
      (gap ξ η p q p' q' (Decay.collision (full b γ) (u t) (u t)) v) (Icc 0 T) t :=
  (derivative_diff (derivative_diff (hu.equation t ht) η q) ξ p v).sub
    (derivative_diff (derivative_diff (hu.equation t ht) η q') ξ p' v)

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
