import FengWangKac.BoltzmannEntropyCompactSquare
import FengWangKac.BoltzmannDecayWeight

/-! # A fourth moment controls the integral of the square root -/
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
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def rootPrice (J : ℝ) := J + ∫ v : Velocity, (bracket v^4)⁻¹

theorem root (hf : LogSlice f c C a A L) (hJ : moment 4 f ≤ J) :
    Expected volume (fun v => √(f v)) (rootPrice J) := by
  have h : Expected volume (Relaxation.weight 4 f) J :=
    ⟨weight_int hf (by decide : 0 < 4),hJ⟩
  refine (h.add ⟨integrable_bracket_inv_four,le_rfl⟩).mono
    hf.continuous.sqrt.measurable (fun _ => Real.sqrt_nonneg _) (fun v => ?_)
  let X := bracket v^4
  have hx : 0 < X := pow_pos (bracket_pos _) _
  apply le_of_mul_le_mul_left _ hx
  change X * √(f v) ≤ X * (X * f v + X⁻¹)
  rw [mul_add,mul_inv_cancel₀ hx.ne']
  nlinarith only [sq_nonneg (X * √(f v)-1/2),
    congrArg (fun z => X^2*z) (Real.sq_sqrt (hf.density.pos v).le)]

theorem moment_le (hf : LogSlice f c C a A L) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hj : moment j f ≤ J) : moment i f ≤ J := by
  refine (integral_mono (weight_int hf hi) (weight_int hf (hi.trans_le hij))
    (fun x => ?_)).trans hj
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one _) hij) (hf.density.pos _).le

theorem split_root (hx : 0 ≤ X) (hy : 0 ≤ Y) (hd : 0 < δ) :
    |X-Y| ≤ δ*(√X+√Y)+(δ^2)⁻¹*(X-Y)^2 := by
  rcases le_total (δ^2) |X-Y| with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),← sq_abs (X-Y), sq |X-Y|]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  calc
    _ = √|X-Y| * √|X-Y| := (Real.mul_self_sqrt (abs_nonneg _)).symm
    _ ≤ δ * (√X+√Y) := by
      have h₁ := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq hd.le] at h₁
      refine mul_le_mul h₁ ?_ (Real.sqrt_nonneg _) hd.le
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,(show |X-Y| ≤ X+Y from abs_le.mpr ⟨by linarith,by linarith⟩).trans ?_⟩
      nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
