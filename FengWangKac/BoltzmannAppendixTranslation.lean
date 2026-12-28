import FengWangKac.BoltzmannAppendixMixed

/-! # Comparison on translated time intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def translateTime (u : ℝ → Velocity → ℝ) (s : ℝ) (t : ℝ) := u (s+t)

theorem add_time (hr : r ∈ Icc 0 (t-s)) : s+r ∈ Icc s t :=
  ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem shifted_derivative (hd : HasDerivAt H d (s+r)) :
    HasDerivAt (fun t => H (s+t)) d r := by
  simpa only [mul_one,Function.comp_def] using
    hd.comp r ((hasDerivAt_id' r).const_add s)

theorem Path.shift (hu : Path b γ u T L) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Path b γ (translateTime u s) (t-s) L := by
  have hm : MapsTo (fun r => s+r) (Icc 0 (t-s)) (Icc 0 T) :=
    fun _ hr => Icc_subset_Icc hs ht (add_time hr)
  refine ⟨sub_nonneg.mpr hst,fun _ hr => hu.second _ (hm hr),
    fun _ hr => hu.nonneg _ (hm hr),fun v =>
      (hu.continuous v).comp (continuous_const.add continuous_id).continuousOn hm,
    fun v r hr => ?_⟩
  exact shifted_derivative (hu.equation v _ ⟨by linarith [hr.1],by linarith [hr.2]⟩)

theorem shifted_comparison (hu : Path b γ (translateTime u s) (t-s) L)
    (hq : Path b γ q T M) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    velocityL1 (u t) (q t) ≤ velocityL1 (u s) (q s)*exp (mixedPrice b γ M*(t-s)) := by
  simpa only [translateTime,add_zero,add_sub_cancel] using stability hu (hq.shift hs hst ht) hb hγ

theorem path_unique (hu : Path b γ u T L) (hq : Path b γ q T M) (hb : b.Folded)
    (hγ : VerySoft γ) (he : u 0 = q 0) (ht : t ∈ Icc 0 T) : u t = q t := by
  refine equal_of_distance (hu.second t ht).continuous (hq.second t ht).continuous
    (hu.integrable ht) (hq.integrable ht) ?_
  have h := stability (hu.restrict ht) (hq.restrict ht) hb hγ
  simpa [he,velocityL1] using h

end Appendix

end FengWangKac.Boltzmann
