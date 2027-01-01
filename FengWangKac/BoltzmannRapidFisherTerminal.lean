import FengWangKac.BoltzmannRapidFisherTransfer
import FengWangKac.BoltzmannRapidFisherSlice

/-! # A common exponent for all polynomially weighted Fisher information -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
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
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

open Relaxation

/-- All polynomial Fisher weights are created at the same diffusion rate. The
estimate is uniform in the kinetic exponent on a closed very soft range. -/
theorem terminal (j : ℕ) (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) :
    ∃ k : ℕ, 0 < k ∧ 2*(j+1) ≤ k ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
    ∃ P > (0:ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ∈ Ioc (0:ℝ) 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment k (u t) ≤ B) →
      (∀ t ∈ Icc 0 T, Expected volume (fun x => u t x^3) B) →
      T^(2/ν₀) * (1 + PowerWeight.info j (u T)) ≤ P := by
  obtain ⟨k,hk,hk',he⟩ := slice j hb
  refine ⟨k,hk,hk',?_⟩
  intro c₀ A₀ B hc ha hB
  obtain ⟨P,hP,h⟩ := he c₀ A₀ B hc ha hB
  have hp := upper_pos j b γ₀ hB
  refine ⟨(1+P)*exp (upper j b γ₀ B + 1),by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hT hl hm h₃
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  obtain ⟨s,hs,hs'⟩ := h hsoft hg hd hu hT hl hm h₃
  have hx : s ∈ Icc (0:ℝ) T := ⟨(half_pos hT.1).le.trans hs.1,hs.2⟩
  have hh := propagate j h₀ hb hν hγ hg hd hu hB
    (fun t ht => (Uniform.moment_le (hu.slice _ ht) hk hk').trans (hm _ ht)) h₃ hx
  have ht := hT.1
  have hν' := hb.exponent.1
  have := PowerWeight.info_nonneg j (u s)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T^(2/ν₀))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul ?_ (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
    ((sub_le_self _ hx.1).trans hT.2))) (exp_pos _).le (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add (Real.rpow_le_one ht.le hT.2 (by positivity)) hs'

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
