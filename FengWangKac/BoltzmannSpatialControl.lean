import FengWangKac.BoltzmannSpatialRows

/-! # Local comparison on all positive regular intervals without a power restriction -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

open Partial Partial.Smoothing

theorem extend_left (hs : 0 < s) (hb : LocallyBounded u s)
    (hM : 0 < M) (hm : ∀ r ∈ Icc s t, ∀ᵐ v, u r v ≤ M) :
    ∃ a < s, EndpointStrip.Strip u a t := by
  obtain ⟨d,hd,B,hB,h⟩ := hb
  let ρ := min (s/2) (d/2)
  have hp : 0 < ρ := lt_min (half_pos hs) (half_pos hd)
  have hu : ρ ≤ s/2 := min_le_left _ _
  have hv : ρ ≤ d/2 := min_le_right _ _
  refine ⟨s-ρ,sub_lt_self _ hp,by linarith,max M B,lt_max_of_lt_left hM,fun r hr => ?_⟩
  rcases le_total s r with hl|hl
  · exact (hm r ⟨hl,hr.2⟩).mono fun _ h' => h'.trans (le_max_left _ _)
  have hh : r ∈ ball s d := by
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith [hr.1]
  exact (h r hh).mono fun _ h' => h'.trans (le_max_right _ _)

theorem compact_strip (hs : 0 < s) (ht : s ≤ t) (h : Icc s t ⊆ smoothTimes u) :
    ∃ a < s, EndpointStrip.Strip u a t := by
  obtain ⟨M,hM,hm⟩ := WeightedEndpoint.compact_bound isCompact_Icc h
  exact extend_left hs ((Superlevel.regular_def hs).mp (h (left_mem_Icc.mpr ht))) hM hm

theorem compact_regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hs : 0 < s) (ht : s ≤ t) (h : Icc s t ⊆ smoothTimes u)
    (hd : δ ∈ Ioo (0:ℝ) ν₀) : Regular u s t δ := by
  obtain ⟨a,ha,hh⟩ := compact_strip hs ht h
  exact interior hl hb hh ha hu hd

theorem compact_control (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hs : 0 < s) (ht : s ≤ t) (h : Icc s t ⊆ smoothTimes u) :
    ShortControl b γ u s t := by
  obtain ⟨a,ha,hh⟩ := compact_strip hs ht h
  exact short_control hl hb hh ha hu

theorem local_control (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hs : 0 < s) (h : LocallyBounded u s) :
    ∃ t > s, ShortControl b γ u s t := by
  obtain ⟨d,hd,M,hM,hm⟩ := h
  have hh (r : ℝ) (hr : r ∈ Icc s (s+d/2)) : ∀ᵐ v, u r v ≤ M := by
    apply hm r
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith only [hd,hr.2]
  obtain ⟨a,ha,hh'⟩ := extend_left hs ⟨d,hd,M,hM,hm⟩ hM hh
  exact ⟨_,lt_add_of_pos_right s (half_pos hd),short_control hl hb hh' ha hu⟩

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
