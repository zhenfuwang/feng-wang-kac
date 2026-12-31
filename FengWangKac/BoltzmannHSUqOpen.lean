import FengWangKac.BoltzmannHSUqLocal

/-! # Interior estimates give uniform regularity on every compact regular time set -/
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
/-- A priori interior estimates needed to pass to the smooth equation. -/
def InteriorBounds (S : Scheme b γ f) : Prop :=
  ∀ ⦃a τ T : ℝ⦄, 0 < a → a < τ → τ ≤ T → ∀ (M : ℝ) (k d : ℕ),
    ∃ K > (0:ℝ), ∀ n, (∀ t ∈ Icc a T, ∀ v, S.path n t v ≤ M) →
      ∀ t ∈ Icc τ T, Shape k d K (S.path n t)

def smoothTimes (u : ℝ → Velocity → ℝ) := Ioi 0 \ singular u

theorem regular_open (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) : IsOpen (smoothTimes u) :=
  isOpen_Ioi.sdiff (singular_bounds H hb h).1.isClosed

theorem version_times (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    smoothTimes (version S φ) = smoothTimes u := by
  rw [smoothTimes,smoothTimes,singular_eq H hb h,singular_eq H hb (version_limit h)]

theorem RegularFamily.restrict (h : RegularFamily I flows) (hj : J₀ ⊆ I) :
    RegularFamily J₀ flows := by
  intro k d
  obtain ⟨M,hM,hm⟩ := h k d
  exact ⟨M,hM,fun n t ht => hm n t (hj ht)⟩

theorem RegularFamily.union (h : RegularFamily I flows) (g : RegularFamily J₀ flows) :
    RegularFamily (I ∪ J₀) flows := by
  intro k d
  obtain ⟨M,hM,hm⟩ := h k d
  obtain ⟨N,_,hn⟩ := g k d
  refine ⟨max M N,hM.trans (le_max_left _ _),fun n t ht => ?_⟩
  rcases ht with ht|ht
  · exact (hm n t ht).mono le_rfl le_rfl (le_max_left _ _)
  exact (hn n t ht).mono le_rfl le_rfl (le_max_right _ _)

theorem InteriorBounds.chart (hi : InteriorBounds S) (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) (ht : t ∈ smoothTimes u) :
    ∃ s T, t ∈ Ioo s T ∧ 0 < s ∧ Icc s T ⊆ smoothTimes u ∧
      RegularFamily (Icc s T) (S.path ∘ φ) := by
  obtain ⟨d,hd,hc⟩ := Metric.isOpen_iff.mp (regular_open H hb h) t ht
  let a := t-d/2
  let s := t-d/4
  let T := t+d/2
  have hs : a < s := by unfold a s; linarith
  have ht' : t ∈ Ioo s T := ⟨by unfold s; linarith,by unfold T; linarith⟩
  have hh : Icc a T ⊆ smoothTimes u := by
    intro r hr
    apply hc
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold a T at hr
    exact ⟨by linarith only [hr.1,hd],by linarith only [hr.2,hd]⟩
  have ha : 0 < a := (hh (left_mem_Icc.mpr
    (hs.trans (ht'.1.trans ht'.2)).le)).1
  obtain ⟨M,_,hm⟩ := compact_ceiling H hb h (isCompact_Icc (a := a) (b := T))
    (fun _ hr => ha.le.trans hr.1) (disjoint_left.mpr (fun _ hr => (hh hr).2))
  refine ⟨s,T,ht',ha.trans hs,(Icc_subset_Icc_left hs.le).trans hh,fun k d => ?_⟩
  obtain ⟨K,hK,hk⟩ := hi ha hs (ht'.1.trans ht'.2).le M k d
  exact ⟨K,hK.le,fun n => hk (φ n) (hm n)⟩

theorem InteriorBounds.compact (hi : InteriorBounds S) (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    (hc : IsCompact E) (he : E ⊆ smoothTimes u) :
    RegularFamily E (S.path ∘ φ) := by
  refine hc.induction_on (p := fun E => RegularFamily E (S.path ∘ φ))
    (fun _ _ => ⟨0,le_rfl,by simp⟩) (fun _ _ hst hh => hh.restrict hst)
    (fun _ _ hs ht => hs.union ht) ?_
  intro t ht
  obtain ⟨s,T,ht',_,_,hh⟩ := hi.chart H hb h (he ht)
  exact ⟨Icc s T,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2),hh⟩

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
