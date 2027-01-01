import FengWangKac.BoltzmannSpatialWaiting

/-! # One uniform positive gain up to and including the angular exponent -/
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
  fit : α+η < 1
  profile : η*(4+α) < k*(1-α)
  near : η+q-((1-k)*ν₀-3*η) < a*(3+γ+q)
  far : α*q+η-((1-k)*ν₀-3*η) < a*γ

theorem scales_closed (hγ : VerySoft γ) (hν : ν₀ < 1) (hα : 0 < α) (hu : α ≤ ν₀) :
    Nonempty (Scales γ ν₀ α) := by
  have hv := hα.trans_le hu
  have hx := sub_pos.mpr hν
  let a := ν₀*(1-ν₀)/12
  let k := a/4
  let η := k*(ν₀*(1-ν₀))/10
  let q := min 1 (ν₀+η)
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 < k := by unfold k; positivity
  have he : 0 < η := by unfold η; positivity
  have he' : 10*η = k*(ν₀*(1-ν₀)) := by unfold η; ring
  have h₄ : 4*k = a := by unfold k; ring
  have h₅ : 12*a = ν₀*(1-ν₀) := by unfold a; ring
  have hb := mul_lt_of_lt_one_left hx hν
  have hc := mul_lt_of_lt_one_right hv (show 1-ν₀ < 1 by linarith)
  have h₂ : 10*η < k*ν₀ := he'.trans_lt (mul_lt_mul_of_pos_left hc hk)
  have h₃ : k*ν₀ < k := mul_lt_of_lt_one_right hk hν
  have hq : ν₀ < q := lt_min hν (by linarith)
  have hq' : q ≤ ν₀+η := min_le_right _ _
  refine ⟨⟨a,k,η,q,⟨hα,hu⟩,⟨hq,min_le_left _ _⟩,ha,⟨hk,by linarith⟩,he,?_,?_,?_,?_,?_⟩⟩
  · linarith only [h₂,h₃,h₄,h₅,hc,hv]
  · linarith only [hu,h₂,h₃,h₄,h₅,hb,ha]
  · have ht := he'.trans_lt (mul_lt_mul_of_pos_left hb hk)
    linarith only [ht,he,mul_lt_of_lt_one_right he (hu.trans_lt hν),
      mul_le_mul_of_nonneg_left hu hk.le]
  · have h₆ : a*ν₀ = 4*(k*ν₀) := by rw [← h₄]; ring
    have h₇ : ν₀ < 3+γ+q := by linarith [hγ.1]
    linarith only [h₆,h₂,he,mul_lt_mul_of_pos_left h₇ ha,hq']
  have ht := mul_le_mul hu hq' (hv.trans hq).le hv.le
  linarith only [ht,h₂,h₃,h₄,h₅,ha,mul_lt_mul_of_pos_left hγ.1 ha,
    mul_lt_of_lt_one_left he hν]

theorem scales (hγ : VerySoft γ) (hν : ν₀ < 1) (hα : 0 < α) (hu : α < ν₀) :
    Nonempty (Scales γ ν₀ α) :=
  scales_closed hγ hν hα hu.le

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
