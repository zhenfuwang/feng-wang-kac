import FengWangKac.BoltzmannHSUcStep
import FengWangKac.BoltzmannLongClassical

/-! # Classical regularity for logarithmic solutions with finite first angular moment -/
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

theorem UniformMixed.member {S : Set (Velocity → ℝ)} (h : UniformMixed S) (hf : f ∈ S) :
    MixedCauchy f := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h _ hε
  exact ⟨δ,hδ.1,hd f hf⟩

theorem MixedCauchy.singleton (h : MixedCauchy f) : UniformMixed {f} := by
  intro ε hε
  obtain ⟨δ,hδ,hi⟩ := h _ hε
  refine ⟨min δ 1,⟨lt_min hδ zero_lt_one,min_le_right _ _⟩,?_⟩
  rintro g (rfl : g = f)
  exact hi.reduce le_rfl (min_le_left _ _)

theorem Strip.propagation (hu : Strip b γ u T M C a) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hf : MixedCauchy (u 0)) (ht : t ∈ Icc 0 T) : MixedCauchy (u t) := by
  have hi := hu.data 0 (left_mem_Icc.mpr hu.time)
  exact (hf.singleton.iterate hb hγ hi.ctrl.pos.le hi.nonneg hi.decay T).member
    ⟨b,u,T,t,Below.self hb,hu,rfl,ht,ht.2,rfl⟩

theorem spatial (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ) (hb : FirstMoment b)
    (hi : MixedCauchy (u 0)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 2 (u t) ∧ Jet 8 2 (u t) (secondPrice C a L 8) := by
  obtain ⟨_,_,hs⟩ := strip hu hγ hb.folded
  have hm := hs.propagation hb hγ hi ht
  exact ⟨hm.smooth (slice_c1 (hu.slice _ ht)),upgrade_jet (hu.slice _ ht) hm⟩

theorem classical (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : FirstMoment b) (hi : MixedCauchy (u 0)) (ht : 0 < T) : Classical b γ u T := by
  have hp := regular_path hu hb.folded hγ
  refine ⟨hp.trace ht,fun t ht => hp.nonneg t (Ioc_subset_Icc_self ht),
    fun v => (hp.continuous v).mono Ioc_subset_Icc_self,?_,hp.equation⟩
  intro s hs
  exact ⟨_,fun t ht => (spatial hu hγ hb hi ⟨hs.1.le.trans ht.1,ht.2⟩).2⟩

theorem global_classical (hu : Regular b γ u) (hf : Datum (u 0) C a L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    GlobalClassical b γ u := by
  intro T ht
  obtain ⟨_,K,_,_,_,hs⟩ := hu T ht.le
  exact ⟨classical hs hγ (firstMoment hb hν) (initial hf) ht,
    K,fun t ht v => (hs.slice t ht).bounds.upper_const v⟩

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
