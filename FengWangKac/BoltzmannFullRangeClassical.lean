import FengWangKac.BoltzmannApproxHeightCompact
import FengWangKac.BoltzmannHSUrRegularity

/-! # Smooth convergence on the regular set for all very soft powers below the first angular moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Smoothing
namespace FullRange
open Viscosity.ApproximationHeight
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

theorem version_times (hν : ν₀ < 1)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    smoothTimes (version S φ) = smoothTimes u := by
  rw [smoothTimes,smoothTimes,singular_iff_burst hν hb h,
    singular_iff_burst hν hb (version_limit h)]

theorem regular_open (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    IsOpen (smoothTimes u) :=
  isOpen_Ioi.sdiff (WeightedEndpoint.singular_closed h hb)

theorem chart (hν : ν₀ < 1)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) (ht : t ∈ smoothTimes u) :
    ∃ s T, t ∈ Ioo s T ∧ 0 < s ∧ Icc s T ⊆ smoothTimes u ∧
      RegularFamily (Icc s T) (S.path ∘ φ) := by
  obtain ⟨d,hd,hc⟩ := Metric.isOpen_iff.mp (regular_open hb h) t ht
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
  obtain ⟨M,_,hm⟩ := bounded_on hν hb h (isCompact_Icc (a := a) (b := T))
    (fun _ hr => ha.le.trans hr.1) (disjoint_left.mpr (fun _ hr => (hh hr).2))
  refine ⟨s,T,ht',ha.trans hs,(Icc_subset_Icc_left hs.le).trans hh,fun k d => ?_⟩
  obtain ⟨K,hK,hk⟩ := Smoothing.interior S hb hν ha hs (ht'.1.trans ht'.2).le M k d
  exact ⟨K,hK.le,fun n => hk (φ n) (hm n)⟩

theorem compact (hν : ν₀ < 1)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    (hc : IsCompact E) (he : E ⊆ smoothTimes u) :
    RegularFamily E (S.path ∘ φ) := by
  refine hc.induction_on (p := fun E => RegularFamily E (S.path ∘ φ))
    (fun _ _ => ⟨0,le_rfl,by simp⟩) (fun _ _ hst hh => hh.restrict hst)
    (fun _ _ hs ht => hs.union ht) ?_
  intro t ht
  obtain ⟨s,T,ht',_,_,hh⟩ := chart hν hb h (he ht)
  exact ⟨Icc s T,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2),hh⟩

theorem classical_solution (hν : ν₀ < 1)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    ClassicalOutside b γ (version S φ) := by
  refine ⟨fun _ ht => version_density h ht,fun _ => version_floor S φ,?_,?_,?_⟩
  · rw [version_times hν hb h]
    rintro ⟨t,v⟩ ht
    obtain ⟨s,T,ht',hs,_,hh⟩ := chart hν hb h ht.1
    have he := (hh.restrict Ioo_subset_Icc_self).smooth
      (show Ioo s T ⊆ Ioc 0 T from fun _ hx => ⟨hs.trans hx.1,hx.2.le⟩)
      isOpen_Ioo (convex_Ioo _ _) h
    exact (he.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds ht') univ_mem)).contDiffWithinAt
  · rw [version_times hν hb h]
    intro t ht v
    obtain ⟨s,T,ht',hs,_,hh⟩ := chart hν hb h ht
    have he := (hh.restrict Ioo_subset_Icc_self).derivative
      (show Ioo s T ⊆ Ioc 0 T from fun _ hx => ⟨hs.trans hx.1,hx.2.le⟩)
      isOpen_Ioo h ht' v
    rwa [op,collision_self _ _ (version_density h (show 0 < t from ht.1).le)] at he
  rw [version_times hν hb h]
  intro E hc he
  have hh := compact hν hb h hc he
  exact hh.uniform (hh.values (fun t hx => (show 0 < t from (he hx).1).le) h)

theorem convergence (hν : ν₀ < 1)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    (hc : IsCompact E) (he : E ⊆ smoothTimes (version S φ)) :
    Strongly E (S.path ∘ φ) (version S φ) ∧
      Strongly E (rates S φ) (op b γ (version S φ) (version S φ)) := by
  rw [version_times hν hb h] at he
  have hh := compact hν hb h hc he
  obtain ⟨T,hT⟩ := hc.bddAbove
  have hs : E ⊆ Icc 0 T := fun t ht => ⟨(show 0 < t from (he ht).1).le,hT ht⟩
  exact ⟨hh.strong_version hs h,hh.strong_rates hs h⟩

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
