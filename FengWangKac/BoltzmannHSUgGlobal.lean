import FengWangKac.BoltzmannHSUgMixed

/-! # Joint positive-time smoothness for global trajectories -/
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
theorem global_mixed (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi (0:ℝ) ×ˢ (univ : Set Velocity)) := by
  rintro ⟨t,v⟩ ht
  have ht' : 0 < t := ht.1
  obtain ⟨_,_,_,_,_,hs⟩ := hu (t+1) (by positivity)
  exact ((mixed hs hγ hb (half_pos ht') (by linarith : t/2 < t+1)).contDiffAt
    (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem)).contDiffWithinAt

theorem local_mixed (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Ioc (0:ℝ) T ×ˢ (univ : Set Velocity)) := by
  rintro ⟨t,v⟩ ht
  have ht' : 0 < t := ht.1.1
  have htT : t ≤ T := ht.1.2
  have hm := mixed hu hγ hb (half_pos ht') (by linarith : t/2 < T)
  refine (hm (t,v) ⟨⟨(half_lt_self ht').le,htT⟩,mem_univ v⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioi (t/2) ×ˢ (univ : Set Velocity),prod_mem_nhds
      (Ioi_mem_nhds (half_lt_self ht')) univ_mem,?_⟩
  exact fun x hx => ⟨⟨(show x.1 ∈ Ioi (t/2) from hx.1.1).le,hx.2.1.2⟩,mem_univ _⟩

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
