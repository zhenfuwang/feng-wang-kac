import FengWangKac.BoltzmannCubicChargeTime
import FengWangKac.BoltzmannRapidFisherCreation

/-! # Uniform growth factor independent of the initial Fisher information -/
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

open Fisher.PowerWeight.Retained.CubicCharge
open Fisher.Weighted (reduced reduced_soft)

def upper (j : ℕ) (b : Angular) (γ₀ B : ℝ) :=
  81 * (((2*PowerWeight.factor j)*(b.betaTwo/4+angleMoment b 1)) *
    (B + Relaxation.radialCost (reduced γ₀) B))

theorem upper_pos (j : ℕ) (b : Angular) (γ₀ : ℝ) (hB : 0 < B) :
    0 < upper j b γ₀ B := by
  have := b.second_pos
  have := angleMoment_nonneg b 1
  have := PowerWeight.factor_pos j
  have h : 0 ≤ ∫ z, localPower (reduced γ₀) z := integral_nonneg (localPower_nonneg _)
  unfold upper Relaxation.radialCost
  positivity

theorem expense_bound (j : ℕ) (h₀ : VerySoft γ₀)
    (hγ : γ ∈ Icc γ₀ (-2)) (hm : Relaxation.moment (2*(j+1)) f ≤ B)
    (h₃ : Expected volume (fun x => f x^3) B) (hB : 0 < B) (b : Angular) :
    expense j b γ f ≤ upper j b γ₀ B * (1 + PowerWeight.info j f) := by
  have h : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hr := radial_mono (reduced_soft h₀) (reduced_soft h) (by unfold reduced; linarith [hγ.1])
  have he : fullMean j γ f ≤ B + Relaxation.radialCost (reduced γ₀) B :=
    add_le_add hm (add_le_add (add_le_add hr le_rfl) h₃.le)
  have := b.second_pos
  have := angleMoment_nonneg b 1
  have := PowerWeight.factor_pos j
  have := PowerWeight.info_nonneg j f
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (upper_pos j b γ₀ hB).le)
  rw [PowerWeight.Retained.CubicCharge.expense,upper,← mul_assoc]
  gcongr

theorem propagate (j : ℕ) (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hγ : γ ∈ Icc γ₀ (-2)) (hg : SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hu : LogSolution b γ u T c C a A L)
    (hB : 0 < B) (hm : ∀ t ∈ Icc 0 T, Relaxation.moment (2*(j+1)) (u t) ≤ B)
    (h₃ : ∀ t ∈ Icc 0 T, Expected volume (fun x => u t x^3) B) (hs : s ∈ Icc 0 T) :
    1 + PowerWeight.info j (u T) ≤ (1 + PowerWeight.info j (u s)) *
      exp ((upper j b γ₀ B+1)*(T-s)) := by
  have h : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hz := shifted_log hu hs
  have he := exponential j hz hb h hν hg hd (B := upper j b γ₀ B)
    (fun r hr => expense_bound j h₀ hγ
      (hm (s+r) ⟨by linarith [hr.1,hs.1],by linarith [hr.2]⟩)
      (h₃ (s+r) ⟨by linarith [hr.1,hs.1],by linarith [hr.2]⟩) hB b)
    (right_mem_Icc.mpr hz.time)
  simpa only [translateTime,add_zero,add_sub_cancel] using he

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
