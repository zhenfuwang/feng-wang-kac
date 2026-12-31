import FengWangKac.BoltzmannPowerWeightUniform
import FengWangKac.BoltzmannHSEabLimit

/-! # Inverse-square potentials of polynomially weighted densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedPotentials

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable {j₀ : ℕ} {X₀ Y₀ μ θ σ χ P₀ D₀ : ℝ}
variable {F G : Velocity → ℝ} {x₀ : Velocity}
variable {d₀ : ℝ → ℝ}

theorem square_fisher (hd : Differentiable ℝ g) (hp : ∀ v, 0 < g v) (v : Velocity) :
    ‖logGradient (fun z => g z^2) v‖^2 * g v^2 = 4 * energyDensity g v := by
  let p := fun z => g z^2
  have hv := hp v
  have h : HasFDerivAt p ((2*g v) • fderiv ℝ g v) v := by
    simpa only [nsmul_eq_mul,Nat.reduceSub,pow_one,Nat.cast_ofNat] using
      ((hd v).hasFDerivAt.pow 2)
  have hd' : ‖logGradient p v‖ = (g v^2)⁻¹ * (2*g v * ‖fderiv ℝ g v‖) := by
    rw [score_norm]
    unfold logDensity
    rw [fderiv.log h.differentiableAt (pow_pos hv 2).ne',
      norm_smul,h.fderiv,norm_smul,Real.norm_of_nonneg (show 0 ≤ (p v)⁻¹ from
        inv_nonneg.mpr (sq_nonneg _)),Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*g v)]
  rw [hd',energyDensity]
  field_simp
  ring

theorem root_hardy (hd : Differentiable ℝ g) (hp : ∀ v, 0 < g v)
    (hi : Integrable (fun v => g v^2)) (he : Expected volume (energyDensity g) B)
    (x : Velocity) :
    Expected volume (fun v => (‖v-x‖^2)⁻¹ * g v^2) (4*B) := by
  have hu := he.scale (by norm_num : (0:ℝ) ≤ 4)
  have ha : Expected volume (fun v => ‖logGradient (fun z => g z^2) v‖^2 * g v^2) (4*B) := by
    simp_rw [square_fisher hd hp]
    exact hu
  obtain ⟨hi',hb⟩ := fisher_hardy (hd.pow 2) (fun v => pow_pos (hp v) _)
    hi ha.integrable ha.le x
  exact ⟨hi',hb⟩

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
