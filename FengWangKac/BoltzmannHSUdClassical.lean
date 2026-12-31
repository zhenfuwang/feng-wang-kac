import FengWangKac.BoltzmannHSUdSmooth

/-! # Instantaneous classical regularity for power-law angular kernels -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
/-- The angular smoothing is effective at every positive time. No classical
second derivative at time zero or finite first angular moment is required. -/
theorem spatial (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ 2 (u t) ∧ Jet 8 2 (u t) (secondPrice C a L 8) := by
  obtain ⟨α,ha,B,hB,hm⟩ := third_modulus hu hγ hb ht
  obtain ⟨M,_,hs⟩ := strip hu hγ hb.folded
  have hf := hu.slice t (Ioc_subset_Icc_self ht)
  have hc := hm.smooth (hs.data t (Ioc_subset_Icc_self ht)).ctrl (slice_c1 hf) ha hB
  have he := slice_second hf 8
  have hd := (slice_first hf 8).mono (show firstPrice C a L 8 ≤ secondPrice C a L 8
    from le_max_left _ _)
  exact ⟨hc,jet_of_two hc he.value hd.derivative.value (hessian_bound he hc)⟩

theorem classical (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 < T) : Classical b γ u T := by
  have hp := regular_path hu hb.folded hγ
  refine ⟨hp.trace ht,fun t ht => hp.nonneg t (Ioc_subset_Icc_self ht),
    fun v => (hp.continuous v).mono Ioc_subset_Icc_self,?_,hp.equation⟩
  intro s hs
  exact ⟨_,fun t ht => (spatial hu hγ hb ⟨hs.1.trans_le ht.1,ht.2⟩).2⟩

theorem global_classical (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) : GlobalClassical b γ u := by
  intro T ht
  obtain ⟨_,K,_,_,_,hs⟩ := hu T ht.le
  exact ⟨classical hs hγ hb ht,K,fun t ht v => (hs.slice t ht).bounds.upper_const v⟩

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
