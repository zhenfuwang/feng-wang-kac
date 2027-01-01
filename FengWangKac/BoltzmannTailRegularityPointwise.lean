import FengWangKac.BoltzmannTailRegularityHigher

/-! # The pointwise collision equation and uniform moduli on a full half-line -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open Spatial Comparison EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem on_tail (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : δ ∈ Ioo ν₀ 1) (h : RegularFrom u s δ) :
    ∃ K ≥ (1:ℝ), Spatial.Pointwise b γ ν₀ δ u (Ioi s) K := by
  obtain ⟨K,hK,hp⟩ := on_finite hl hb hs hd h
  have he {t} (ht : t ∈ Ioi s) : t ∈ Ioo s (t+1) := ⟨ht,lt_add_one _⟩
  refine ⟨K,hK,fun t ht => (hp _).density _ (he ht),
    fun t ht => (hp _).bounds _ (he ht),fun t ht => (hp _).collision _ (he ht),?_⟩
  intro t ht r hr
  exact (hp (max t r+1)).regularity _ ⟨ht,(le_max_left _ _).trans_lt (lt_add_one _)⟩
    _ ⟨hr,(le_max_right _ _).trans_lt (lt_add_one _)⟩

/-- One exponent and one constant for every pair of times in the late half-line,
with no restriction on the velocities. -/
theorem pointwise (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    ∃ T > (0:ℝ), ∃ δ ∈ Ioo ν₀ 1, ∃ K ≥ (1:ℝ),
      Spatial.Pointwise b γ ν₀ δ u (Ici T) K := by
  obtain ⟨s,hs,M,hM,hm⟩ := eventual hl hb hc
  have h : BoundedFrom u s := ⟨hs.le,M,hM,fun y hy => (hm y hy).2⟩
  obtain ⟨δ,hd,hh⟩ := late_exponent S.soft hb.exponent.1 (by linarith [S.soft.1])
  obtain ⟨K,hK,hp⟩ := on_tail hl hb (by positivity : 0 ≤ s+1) hd
    (hh hl hb h (lt_add_one _))
  exact ⟨s+1+1,by positivity,δ,hd,K,hK,hp.restrict (Ici_subset_Ioi.mpr (lt_add_one _))⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
