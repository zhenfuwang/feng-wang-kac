import FengWangKac.BoltzmannFullRangeDistance

/-! # Uniform weighted estimates on closed, possibly unbounded sets of regular times -/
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

theorem closed_family (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsClosed E) (he : E ⊆ smoothTimes u) :
    ∃ N : ℕ, RegularFamily E (S.path ∘ (fun n => φ (n+N))) := by
  obtain ⟨T,hT,N,hN⟩ := UniformInterior.late_family S hb hν
  have h₁ := compact hν hb h (isCompact_Icc.inter_left hc :
    IsCompact (E ∩ Icc 0 T)) (fun _ hx => he hx.1)
  have h₂ := hN (fun n => φ (n+N)) fun n =>
    (Nat.le_add_left _ _).trans (h.strict.id_le (n+N))
  have h₃ : RegularFamily (E ∩ Icc 0 T) (S.path ∘ (fun n => φ (n+N))) := by
    intro k d
    obtain ⟨M,hM,hm⟩ := h₁ k d
    exact ⟨M,hM,fun n => hm (n+N)⟩
  refine ⟨N,(h₃.union h₂).restrict (fun t ht => ?_)⟩
  rcases le_total t T with hh|hh
  · exact Or.inl ⟨ht,(show 0 < t from (he ht).1).le,hh⟩
  exact Or.inr hh

theorem values (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (ht : t ∈ smoothTimes u) (x : Velocity) :
    Tendsto (fun n => S.path (φ n) t x) atTop (𝓝 (version S φ t x)) := by
  have he : {t} ⊆ smoothTimes u := singleton_subset_iff.mpr ht
  have h₁ := compact hν hb h isCompact_singleton he
  exact h₁.values (singleton_subset_iff.mpr (show 0 < t from ht.1).le) h _ rfl x

theorem shifted_values (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (he : E ⊆ smoothTimes u) (N : ℕ) :
    ∀ t ∈ E, ∀ v, Tendsto (fun n => S.path (φ (n+N)) t v) atTop (𝓝 (version S φ t v)) := by
  have hs : StrictMono (fun n : ℕ => n+N) := fun _ _ hn => Nat.add_lt_add_right hn N
  exact fun t ht v => (values hν hb h (he ht) v).comp hs.tendsto_atTop

theorem closed_bounds (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsClosed E) (he : E ⊆ smoothTimes u) :
    Uniform E (version S φ) := by
  obtain ⟨N,hN⟩ := closed_family hν hb h hc he
  exact hN.uniform (shifted_values hν hb h he N)

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
