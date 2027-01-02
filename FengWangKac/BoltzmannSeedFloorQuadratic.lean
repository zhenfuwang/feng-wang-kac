import FengWangKac.BoltzmannSeedFloorTime

/-! # Quadratic ball growth from unweighted Fisher information alone -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem growth (hf : Density f) (hc : Expected volume (fun v => f v^3) B)
    (hK : π*4/3 + B ≤ K) : CapMass.Growth f 0 K 2 := by
  intro r hr _ _
  apply CapMass.peak_le
  intro x
  have hi : IntegrableOn (fun _ => r⁻¹) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hj := (hc.integrable.integrableOn (s := closedBall x r)).const_mul (r^2)
  have h : ∀ v, f v ≤ r⁻¹ + r^2*(f v^3) := by
    intro v
    rcases le_total (f v) r⁻¹ with ha|ha
    · exact ha.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg (hf.nonneg _) _)))
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hz := one_le_pow₀ (show 1 ≤ r*f v by simpa [hr.ne'] using mul_le_mul_of_nonneg_left ha hr.le) (n := 2)
    linarith only [mul_le_mul_of_nonneg_right hz (hf.nonneg v)]
  have h₁ := integral_mono hf.integrable.integrableOn (hi.add hj) h
  simp only [Pi.add_apply] at h₁
  rw [integral_add hi hj,setIntegral_const,smul_eq_mul,volume_velocity_ball x hr.le,
    integral_const_mul] at h₁
  have h₂ := (setIntegral_le_integral (s := closedBall x r) hc.integrable
    (ae_of_all _ (fun v => pow_nonneg (hf.nonneg v) 3))).trans hc.le
  refine (CapMass.sample_ball hf hr x).trans (h₁.trans ?_)
  rw [Real.rpow_two,show π*4/3*r^3*r⁻¹ = π*4/3*r^2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg r),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)]

def capCost (I : ℝ) := max 1 (π*4/3 + UniformCrossing.cube I)

theorem common_growth (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : LogSolution b γ u T c C a A L) (hi : Fisher.information (u 0) ≤ I)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    CapMass.Growth (u t) 0 (capCost I) 2 :=
  growth (SharpCooling.density (hu.slice _ ht))
    ((Fisher.regular_cubic hu hb hγ hg hd ht).trans (Uniform.cubic_cap hi)) (le_max_right _ _)

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
