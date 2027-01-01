import FengWangKac.BoltzmannUniformCrossingLoss
import FengWangKac.BoltzmannUniformCrossingBudget
import FengWangKac.BoltzmannSharpPeakInverse

/-! # Uniform inverse height inequality with exponent tending to zero -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

open Fisher.PowerWeight
open Peaks Appendix.Regularized

def order (γ ν : ℝ) := (-2-γ-ν)*(1-ν)⁻¹

theorem order_pos (hc : γ+ν₀ < -2) (hν : ν₀ < 1) : 0 < order γ ν₀ :=
  mul_pos (by linarith) (inv_pos.mpr (by linarith))

def coefficient (b : Angular) (γ₀ R : ℝ) := 2*b.betaTwo*(Morrey.price γ₀ + R) + 1

theorem coefficient_pos (b : Angular) (γ₀ : ℝ) (hR : 0 < R) : 0 < coefficient b γ₀ R := by
  have := b.second_pos
  have := Morrey.price_nonneg γ₀
  unfold coefficient
  positivity

theorem kinetic (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (he : γ₀ ≤ γ) (hc : γ+ν₀ < -2)
    (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f v) (hJ : 0 ≤ J)
    (hp : Expected volume (Fisher.LocalCap.Nested.Endpoint.Polynomial.potential 0 f v (2+ν₀)) (R*(1+J))) :
    softQ b γ f v ≤ coefficient b γ₀ R * (1+J)*(f v)^(1+order γ ν₀) -
      (f v)^(1+order γ ν₀) := by
  have hx := hf.density.pos v
  have hi := loss_bound hγ hf.density hf.continuous hm
    (by linarith only [hc] : 0 ≤ -2-γ-ν₀) (by ring)
    (mul_inv_cancel₀ (sub_pos.mpr hν).ne') hp
  have hh : Morrey.price γ ≤ Morrey.price γ₀ := radial_mono h₀ hγ he
  have hb' := b.second_pos
  have hl : 2*b.betaTwo*(Morrey.price γ + R*(1+J)) ≤ coefficient b γ₀ R*(1+J)-1 := by
    unfold coefficient
    linarith only [hJ,mul_le_mul_of_nonneg_left hh hb'.le,
      mul_nonneg (mul_nonneg hb'.le (Morrey.price_nonneg γ₀)) hJ]
  refine (Critical.peak_drift hγ hb hf hm).trans ?_
  rw [← sub_one_mul,Real.rpow_add hx,Real.rpow_one]
  unfold order
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*b.betaTwo*f v)).trans ?_
  convert mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ f v * (f v)^((-2-γ-ν₀)*(1-ν₀)⁻¹)) using 1
  ring

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
