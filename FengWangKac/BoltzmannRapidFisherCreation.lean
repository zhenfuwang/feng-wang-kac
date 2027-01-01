import FengWangKac.BoltzmannRapidFisherWeighted
import FengWangKac.BoltzmannRapidFisherAbsorb

/-! # Creation of Fisher information at the angular diffusion rate -/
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

open Relaxation Partial.FisherCreation

/-- Fisher creation at the parabolic exponent for angular order ν₀. Neither the initial
information nor the constants in the upper Gaussian and derivative bounds enter K. -/
theorem creation (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ n : ℕ, 0 < n ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B → ∃ K > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      VerySoft γ → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment n (u t) ≤ B) →
      (∀ t ∈ Icc 0 T, Expected volume (fun x => u t x^3) B) →
      ∀ t ∈ Icc 0 T, t^((2:ℝ)/ν₀)*information (u t) ≤ K := by
  have hν := hb.exponent.1
  obtain ⟨i,hi⟩ := exists_nat_gt (((2*(0+1)+3 : ℕ):ℝ)/ν₀)
  have hk := ((div_lt_iff₀ hν).mp hi).le
  have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by
    intro hi₀
    rw [hi₀,Nat.cast_zero] at hi
    exact (not_lt_of_ge (by positivity)) hi)
  refine ⟨order 0 i,order_pos 0 i,?_⟩
  intro c₀ A₀ B hc ha hB
  let D₀ := UniformScore.factor c₀ A₀ l ν₀ * 2^3
  have hp : 0 < D₀ := mul_pos (factor_pos hc hb.lower_pos _ _) (by norm_num)
  obtain ⟨r,hr,hR⟩ := small_scale hp hν (by positivity : 0 < 1/(4*(2/ν₀)))
  have hz := cost_nn c₀ A₀ r
  have ham := amount_pos hB
  refine ⟨2*cost c₀ A₀ r*amount B+1,by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hT hl hm hf₃ t ht
  have hq : 0 < 2/ν₀ := by positivity
  have h₁ : ContinuousOn (fun t : ℝ => t^(2/ν₀)*information (u t)) (Icc 0 T) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hq.le)).mul
      (Approximation.information_continuous hu)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.time) h₁
  refine (hmax ht).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  change s^(2/ν₀)*information (u s) ≤ _
  rcases hs.1.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow hq.ne',zero_mul]
    positivity
  have h₂ := Partial.FisherCreation.dissipation hu hb hγ hg hd ⟨he,hs.2⟩ (p := 2/ν₀)
    (fun r hr => hmax (Icc_subset_Icc_right hs.2 hr))
  have hf := hu.slice _ hs
  refine absorb₂ (B := amount B) (c₀ := c₀) (A₀ := A₀) hν ⟨he,hs.2.trans hT⟩ hr
    (Center.diss_nonneg b γ hf.density) hR h₂ ?_
  intro ρ hρ
  exact (Partial.UniformCrossing.information_le hf 0).trans
    (weighted_local 0 hf hc ha (hl s hs) hγ hb hρ hi' hk (hm s hs) (hf₃ s hs))

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
