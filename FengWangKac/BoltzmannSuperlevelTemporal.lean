import FengWangKac.BoltzmannSuperlevelSingular
import FengWangKac.BoltzmannLogPeakGlobal
import FengWangKac.BoltzmannRightCostGlobal

/-! # One-sided tests at every supercritical singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

open Partial Partial.Smoothing RightPeak

theorem finite_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    FiniteOnRight (-γ-2) u T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  rw [regular_def ht]
  constructor
  · intro h
    obtain ⟨K,hK⟩ := RadialTrace.finite_gain hl P₂ hb ht.le h
    exact regular_of_power hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) ht
      (by linarith only [P₂.gain]) hK
  intro h
  exact ⟨1,one_pos,weak_implies ((Renewal.decay_of_local hl ht.le P₂.pos h).weak hl P₂.pos ht.le)
    one_pos⟩

theorem weak_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    WeakPeakAt (-γ-2) u T ↔ T ∈ smoothTimes u := by
  refine ⟨fun h => (finite_at hl hb hc ht).mp ⟨1,one_pos,weak_implies h one_pos⟩,fun h => ?_⟩
  have ha : 0 < -γ-2 := by linarith only [S.below]
  exact (Renewal.decay_of_local hl ht.le ha ((regular_def ht).mp h)).weak hl ha ht.le

theorem decay_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    RightDecayAt (-γ-2) u T ↔ T ∈ smoothTimes u := by
  have ha : 0 < -γ-2 := by linarith only [S.below]
  exact ⟨fun h => (weak_at hl hb hc ht).mp (h.weak hl ha ht.le),fun h =>
    Renewal.decay_of_local hl ht.le ha ((regular_def ht).mp h)⟩

theorem mass_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    MassTime.Test u (-γ-2) T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  refine ⟨fun h => ?_,fun h => MassTime.from_weak hl ht.le ⟨P₂.pos,P₂.sub⟩
    ((finite_at hl hb hc ht).mpr h)⟩
  exact (regular_def ht).mpr ((regular_power_iff hl hb rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht).mpr (MassTime.gain hl hb hc ht.le h))

theorem log_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    LogPeak.LogBound u (-γ-2) T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  exact ⟨fun h => (mass_at hl hb hc ht).mp
    (LogPeak.to_test hl ht.le ⟨P₂.pos,P₂.sub⟩ h),fun h =>
      LogPeak.from_finite P₂.pos ((finite_at hl hb hc ht).mpr h)⟩

theorem potential_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    RightCost.Test u (-γ-2) ν₀ T ↔ T ∈ smoothTimes u := by
  rw [regular_def ht]
  constructor
  · intro h
    exact (regular_power_iff hl hb rfl
      (by linarith : 2 ≤ -(γ+ν₀)) ht).mpr (h.gain hl hb hc ht.le)
  rintro ⟨d,hd,M,hM,hm⟩
  have hA : -γ-2 ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith only [S.below],by linarith only [S.soft.1]⟩
  refine RightCost.from_bounds hl ht.le (lt_add_of_pos_right T (half_pos hd)) hA hM ?_ ν₀
  intro t hh
  apply hm
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh.1.le)]
  linarith only [hh.2,hd]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
