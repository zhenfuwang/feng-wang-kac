import FengWangKac.BoltzmannTailRegularityCutoff

/-! # Uniform smoothing at a fixed delay on arbitrary time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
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

open Superlevel

theorem interior (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : 0 < d) (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ M > (0:ℝ), ∀ s T, 0 ≤ s → (∀ y ∈ Icc s T, Superlevel.Control (u y) γ R K) →
      ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨k,p,hk,hp⟩ := Superlevel.choose_order hb.exponent.1
  obtain ⟨B,_,hw⟩ := hl.moment p (by omega)
  obtain ⟨U,L,M,h⟩ := Superlevel.choose_schedule hb.exponent.1 hb.lower_pos hR hK hd hk hp b B
  have hM := h.base_pos
  exact ⟨2*M,by positivity,fun s T hs hc _ => h.bounded hl hb hs hc hw⟩

theorem smoothing (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : 0 < d) (hK : 0 ≤ K) :
    ∃ M > (0:ℝ), ∀ s T, 0 ≤ s →
      (∀ y ∈ Icc s T, ∀ v, Expected volume (fun w => ‖w-v‖^γ*u y w) K) →
      ∀ t ∈ Icc (s+d) T, ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨B₂,_,hh⟩ := hl.moment 2 (by decide)
  let C := 4*(B₂+Fisher.cubicCap f)
  let R := max C 1
  have hu : 1 ≤ R := le_max_right _ _
  have hr : C ≤ R^2 := (le_max_left _ _).trans (le_self_pow₀ hu (by decide))
  obtain ⟨M,hM,hi⟩ := interior hl hb hd (zero_lt_one.trans_le hu) hK
  refine ⟨M,hM,fun s T hs hc => hi s T hs (fun y hy => ?_)⟩
  have ht := hs.trans hy.1
  exact ⟨hl.density _ ht,S.soft,zero_lt_one.trans_le hu,hK,hc _ hy,
    _,_,hh _ ht,hl.cubic ht,hr⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
