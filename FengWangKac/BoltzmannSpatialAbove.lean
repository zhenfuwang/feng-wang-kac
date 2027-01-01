import FengWangKac.BoltzmannSpatialControl

/-! # Uniform velocity Hölder regularity strictly above the angular singularity -/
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

/-- The exponent depends only on the collision exponents. The same choice
works on every bounded strip, with arbitrary positive waiting time. -/
theorem beyond (hγ : VerySoft γ) (hv : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ α ∈ Ioo ν₀ 1, ∀ {b : Angular} {β : ℝ → ℝ} {l D : ℝ}
      {f : Velocity → ℝ} {S : Scheme b γ f} {φ : ℕ → ℕ} {u : ℝ → Velocity → ℝ}
      {s t T : ℝ}, S.Limit φ u → PowerAngles b β ν₀ (π/2) l D →
      EndpointStrip.Strip u s T → s < t → Regular u t T α := by
  obtain ⟨Δ⟩ := scales_closed hγ hu hv le_rfl
  refine ⟨ν₀+Δ.η,⟨lt_add_of_pos_right _ Δ.gain,Δ.fit⟩,?_⟩
  intro b β l D f S φ u s t T hl hb hs ht
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  obtain ⟨n,hn⟩ := exists_nat_ge (ν₀/Δ.η)
  have hh := Δ.iterate hl hb hs n ha
  rw [min_eq_left (((div_le_iff₀ Δ.gain).mp hn).trans
    (le_add_of_nonneg_right Δ.gain.le))] at hh
  exact Δ.improve hl hb (hh.available hl hb (hs.1.trans ha.le) ⟨hv,hu⟩)
    ⟨hv.le,le_rfl⟩ (hs.1.trans ha.le) ha'

open Partial Partial.Smoothing

theorem above (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) :
    ∃ α ∈ Ioo ν₀ 1, ∀ {s t : ℝ}, 0 < s → s ≤ t → Icc s t ⊆ smoothTimes u →
      Regular u s t α := by
  obtain ⟨α,ha,hh⟩ := beyond S.soft hb.exponent.1 hu
  refine ⟨α,ha,?_⟩
  intro s t hs ht h
  obtain ⟨d,hd,hh'⟩ := compact_strip hs ht h
  exact hh hl hb hh' hd

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
