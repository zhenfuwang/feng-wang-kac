import FengWangKac.BoltzmannHSUfJets

/-! # Positive-time spatial smoothing to all orders with rapid decay -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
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

/-- Every finite order has a positive Hölder exponent independent of the
decay order. Bounds are uniform on closed positive-time subintervals. -/
theorem all_orders (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (n : ℕ) :
    ∃ α, Strong u T (n+2) α :=
  (initial hu hγ hb).higher hu hγ hb n

/-- The entire jet of any prescribed order decays faster than every
polynomial, uniformly on each closed interval away from the initial time. -/
theorem rapid (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (k d : ℕ) (hτ : 0 < τ) :
    ∃ M > 0, ∀ t ∈ Icc τ T, Jet k d (u t) M := by
  obtain ⟨_,hs⟩ := all_orders hu hγ hb d
  obtain ⟨M,hM,hm⟩ := hs.decay k τ hτ
  exact ⟨M,hM,fun t ht => (hm t ht).jet.lower.lower⟩

theorem smooth (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ ∞ (u t) := by
  refine contDiff_infty.mpr fun d => ?_
  obtain ⟨_,hs⟩ := all_orders hu hγ hb d
  obtain ⟨_,_,hm⟩ := hs.decay 0 t ht.1
  exact (hm t (left_mem_Icc.mpr ht.2)).smooth.of_le
    (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem global_rapid (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (k d : ℕ) (hτ : 0 < τ) (hT : τ ≤ T) :
    ∃ M > 0, ∀ t ∈ Icc τ T, Jet k d (u t) M := by
  obtain ⟨_,_,_,_,_,hs⟩ := hu T (hτ.le.trans hT)
  exact rapid hs hγ hb k d hτ

theorem global_smooth (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 < t) :
    ContDiff ℝ ∞ (u t) := by
  obtain ⟨_,_,_,_,_,hs⟩ := hu t ht.le
  exact smooth hs hγ hb ⟨ht,le_rfl⟩

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
