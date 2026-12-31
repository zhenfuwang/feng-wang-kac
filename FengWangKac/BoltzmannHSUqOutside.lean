import FengWangKac.BoltzmannHSUqOpen

/-! # The full classical equation outside the singular set -/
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
/-- A strictly positive solution satisfying the pointwise equation and
all weighted spatial estimates on its regular set of times. -/
structure ClassicalOutside (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  density : ∀ t ≥ 0, PositiveDensity (u t)
  floor : ∀ T ≥ 0, ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ v, bell c A v ≤ u t v
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (smoothTimes u ×ˢ (univ : Set Velocity))
  equation : ∀ t ∈ smoothTimes u, ∀ v,
    HasDerivAt (fun s => u s v) (softQ b γ (u t) v) t
  decay : ∀ E : Set ℝ, IsCompact E → E ⊆ smoothTimes u → Uniform E u

theorem InteriorBounds.classical (hi : InteriorBounds S) (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    ClassicalOutside b γ (version S φ) := by
  refine ⟨fun _ ht => version_density h ht,fun _ => version_floor S φ,?_,?_,?_⟩
  · rw [version_times H hb h]
    rintro ⟨t,v⟩ ht
    obtain ⟨s,T,ht',hs,_,hh⟩ := hi.chart H hb h ht.1
    have he := (hh.restrict Ioo_subset_Icc_self).smooth
      (show Ioo s T ⊆ Ioc 0 T from fun _ hx => ⟨hs.trans hx.1,hx.2.le⟩)
      isOpen_Ioo (convex_Ioo _ _) h
    exact (he.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds ht') univ_mem)).contDiffWithinAt
  · rw [version_times H hb h]
    intro t ht v
    obtain ⟨s,T,ht',hs,_,hh⟩ := hi.chart H hb h ht
    have he := (hh.restrict Ioo_subset_Icc_self).derivative
      (show Ioo s T ⊆ Ioc 0 T from fun _ hx => ⟨hs.trans hx.1,hx.2.le⟩)
      isOpen_Ioo h ht' v
    rwa [op,collision_self _ _ (version_density h (show 0 < t from ht.1).le)] at he
  rw [version_times H hb h]
  intro E hc he
  have hh := hi.compact H hb h hc he
  exact hh.uniform (hh.values (fun t hx => (show 0 < t from (he hx).1).le) h)

theorem InteriorBounds.strong (hi : InteriorBounds S) (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    (hc : IsCompact E) (he : E ⊆ smoothTimes (version S φ)) :
    Strongly E (S.path ∘ φ) (version S φ) ∧
      Strongly E (rates S φ) (op b γ (version S φ) (version S φ)) := by
  rw [version_times H hb h] at he
  have hh := hi.compact H hb h hc he
  obtain ⟨T,hT⟩ := hc.bddAbove
  have hs : E ⊆ Icc 0 T := fun t ht => ⟨(show 0 < t from (he ht).1).le,hT ht⟩
  exact ⟨hh.strong_version hs h,hh.strong_rates hs h⟩

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
