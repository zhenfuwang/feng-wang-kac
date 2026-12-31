import FengWangKac.BoltzmannWeightedRieszBudget

/-! # Strong time integrability of the polynomially weighted potentials -/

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

/-- Only the constant depends on the weight. A single time function
controls all centers simultaneously, at the exact power ν/σ. -/
theorem spacetime (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hT : 0 ≤ T) (j : ℕ) (hσ : 0 < σ) (he : σ < ν₀) :
    ∃ Z : ℝ → ℝ, Measurable Z ∧ (∀ t, 0 < Z t) ∧
      IntegrableOn (fun t => Z t ^ (ν₀/σ)) (Ioc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x,
        Expected volume (potentials j σ (u t) (canonical (u t)) x) (Z t) := by
  obtain ⟨K,hK,hz⟩ := joint hl hb hu T j hσ he
  have hp (t) := zero_lt_one.trans_le (bill_ge S φ t)
  refine ⟨fun t => bill S φ t ^ (σ/ν₀) * K,
    ((bill_meas S φ).pow_const _).mul_const _,fun t => mul_pos (Real.rpow_pos_of_pos (hp _) _) hK,
    ?_,hz⟩
  have hn := hb.exponent.1
  have hh (t) : (bill S φ t ^ (σ/ν₀) * K) ^ (ν₀/σ) = bill S φ t * K^(ν₀/σ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hp _).le _) hK.le,← Real.rpow_mul (hp _).le,
      show σ/ν₀*(ν₀/σ) = 1 by field_simp,Real.rpow_one]
  simp_rw [hh]
  exact (budget S φ hT).integrable.mul_const _

theorem mass (hf : Viscosity.Density f) {V : Velocity → Velocity}
    (h : Expected volume (potentials j σ f V x₀) B) :
    Expected volume (fun v => bracket v^j * (f v * ‖v-x₀‖^(-(2+σ)))) B := by
  have hh := hf.measurable
  refine h.mono (by unfold bracket; fun_prop) (fun v => mul_nonneg (pow_nonneg (bracket_pos v).le _)
    (mul_nonneg (hf.nonneg v) (Real.rpow_nonneg (norm_nonneg _) _))) (fun v => ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))) (pow_nonneg (bracket_pos _).le _)

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
