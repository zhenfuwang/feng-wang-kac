import FengWangKac.BoltzmannWeightedRieszInterpolation
import FengWangKac.BoltzmannWeightedRieszInverse

/-! # Uniform control of density and Fisher potentials at all centers -/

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

theorem mass_eq (hα : 0 < α) (f : Velocity → ℝ) (x v : Velocity) :
    weightedMass f x α v = ‖v-x‖^(-α) * base f x v := by
  rw [weightedMass,base]
  rcases (norm_nonneg (v-x)).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by linarith : -(2+α) ≠ 0),zero_pow (by decide : 2 ≠ 0),
      inv_zero,zero_mul,mul_zero,mul_zero]
  rw [neg_add,Real.rpow_add h,Real.rpow_neg h.le,Real.rpow_two]
  ring

def potentials (j : ℕ) (σ : ℝ) (f : Velocity → ℝ) (G : Velocity → Velocity) (x v : Velocity) :=
  bracket v^j * (weightedMass f x σ v + weightedGradient G x σ v)

theorem pair_estimate {V : Velocity → Velocity} (hν : 0 < ν₀) (hσ : 0 < σ) (he : σ < ν₀)
    (hB : 1 ≤ B) (hk : (j:ℝ)+22 ≤ (k:ℝ)*(1-σ/ν₀))
    (hf : Measurable f) (hn : ∀ v, 0 ≤ f v) (hg : Measurable V)
    (h₁ : Expected volume (fun v => bracket v^(j+k) * base f x₀ v) K)
    (h₂ : Expected volume (fun v => bracket v^(j+k) * ‖V v‖^2) M)
    (h₃ : Expected volume (weightedGradient V x₀ ν₀) (R*bracket x₀^22*B))
    (h₄ : Expected volume (weightedMass f x₀ ν₀) (R*bracket x₀^22*B)) :
    Expected volume (potentials j σ f V x₀) (B^(σ/ν₀)*(K+M+2*2^22*R)) := by
  have hm (α : ℝ) : weightedGradient V x₀ α =
      fun v => ‖v-x₀‖^(-α) * ‖V v‖^2 := funext fun _ => mul_comm _ _
  have hx (α) (ha : 0 < α) : weightedMass f x₀ α =
      fun v => ‖v-x₀‖^(-α) * base f x₀ v := funext (mass_eq ha _ _)
  rw [hm] at h₃
  rw [hx _ hν] at h₄
  have hh := interpolation hν hσ he hB hk (by unfold base; fun_prop : Measurable (base f x₀))
    (fun v => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hn v)) h₁ h₄
  have hi := interpolation hν hσ he hB hk (hg.norm.pow_const (2:ℕ))
    (fun v => sq_nonneg _) h₂ h₃
  unfold potentials
  simp_rw [hx _ hσ,hm,mul_add]
  exact (hh.add hi).trans (le_of_eq (by ring))

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
