import FengWangKac.BoltzmannSpatialWaiting

/-! # One uniform positive gain up to any target below the angular exponent -/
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

/-- All members of a finite iteration use the same step size. The strict
inequalities respectively control the return term, the inner error and the
outer error. -/
structure Scales (γ ν₀ α : ℝ) where
  a : ℝ
  k : ℝ
  η : ℝ
  q : ℝ
  target : α ∈ Ioc (0:ℝ) ν₀
  order : q ∈ Ioc ν₀ 1
  cutoff : 0 < a
  slide : k ∈ Ioo (0:ℝ) 1
  gain : 0 < η
  wait : 0 < (1-k)*ν₀-3*η
  fit : α+η < ν₀
  profile : η*(4+α) < k*(1-α)
  near : η+q-((1-k)*ν₀-3*η) < a*(3+γ+q)
  far : α+η-((1-k)*ν₀-3*η) < a*γ

theorem scales (hγ : VerySoft γ) (hν : ν₀ < 1) (hα : 0 < α) (hu : α < ν₀) :
    Nonempty (Scales γ ν₀ α) := by
  let a := (ν₀-α)/12
  let k := a/4
  let η := k*(ν₀-α)/10
  let q := min 1 (ν₀+η)
  have ha : 0 < a := by unfold a; linarith
  have hk : 0 < k := by unfold k; positivity
  have hi : k < 1 := by unfold k a; linarith
  have he : 0 < η := div_pos (mul_pos hk (sub_pos.mpr hu)) (by norm_num)
  have he' : 10*η = k*(ν₀-α) := by unfold η; ring
  have h₁ : 10*η < k := by
    linarith only [he',mul_lt_mul_of_pos_left (show ν₀-α < 1 by linarith) hk]
  have h₂ : 10*η < k*ν₀ := by linarith only [he',mul_pos hk hα]
  have h₃ : k*ν₀ < k := mul_lt_of_lt_one_right hk hν
  have h₄ : 4*k = a := by unfold k; ring
  have h₅ : 12*a = ν₀-α := by unfold a; ring
  have hq : ν₀ < q := lt_min hν (by linarith)
  refine ⟨⟨a,k,η,q,⟨hα,hu.le⟩,⟨hq,min_le_left _ _⟩,ha,⟨hk,hi⟩,he,?_,?_,?_,?_,?_⟩⟩
  · linarith only [h₁,h₃,h₄,h₅,ha,hα]
  · linarith only [h₁,h₄,h₅,ha]
  · linarith only [he,he',mul_lt_of_lt_one_right he (hu.trans hν),h₃]
  · have h₆ : a*ν₀ = 4*(k*ν₀) := by rw [← h₄]; ring
    have h₇ : ν₀ < 3+γ+q := by linarith [hγ.1]
    linarith only [h₆,h₂,he,mul_lt_mul_of_pos_left h₇ ha,
      show q ≤ ν₀+η from min_le_right _ _]
  linarith only [h₁,h₃,h₄,h₅,ha,mul_lt_mul_of_pos_left hγ.1 ha]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
