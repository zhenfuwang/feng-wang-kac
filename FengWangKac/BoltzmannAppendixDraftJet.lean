import FengWangKac.BoltzmannAppendixRayTransfer
import FengWangKac.BoltzmannAppendixClassical

/-! # Auxiliary polynomial derivative bounds from the Gaussian datum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

/-- These constants may depend on the particular regularization. -/
theorem datum_jet (hf : Datum f C a L) : ∃ M, Jet 8 2 f M := by
  let A := C*polynomialPrice a (8+2)
  have he (v) : f v ≤ A * tail (8+2) v := slice_decay hf.slice _ v
  have ht (v) : bracket v^2*f v ≤ A*tail 8 v := by
    refine (mul_le_mul_of_nonneg_left (he v) (sq_nonneg _)).trans_eq ?_
    rw [mul_comm, mul_assoc,tail_cancel]
  have hl := hf.nonneg
  have ha : 0 < A := mul_pos hf.amplitude (polynomialPrice_pos hf.decay _)
  have h₀ (v) : 0 ≤ A*tail 8 v := mul_nonneg ha.le (tail_pos _ _).le
  refine ⟨(1+L+L^2)*A,jet_of_two hf.smooth ?_ ?_ ?_⟩
  · intro v
    have hp := hf.density.pos v
    rw [abs_of_pos hp,mul_assoc]
    refine (le_mul_of_one_le_left hp.le (one_le_pow₀ (bracket_ge_one v) (n := 2))).trans
      ((ht v).trans (le_mul_of_one_le_left (h₀ v) ?_))
    linarith only [hl,sq_nonneg L]
  · intro v
    rw [mul_assoc]
    refine (hf.relative.first v).trans ?_
    have hb := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (bracket_ge_one v) (show (2:ℕ) ≠ 0 by decide)) (hf.density.pos v).le
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [sq_nonneg L]) (hb.trans (ht v))
      (mul_nonneg (bracket_pos _).le (hf.density.pos _).le) (by positivity)
  intro v
  rw [mul_assoc]
  refine (hf.relative.second v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (by linarith) (ht v) (mul_nonneg (sq_nonneg _) (hf.density.pos _).le)
    (by positivity)

abbrev Projection := RayPoint →L[ℝ] Velocity

structure Projected (P Q : Projection) : Prop where
  left : ‖P‖ ≤ 4
  right : ‖Q‖ ≤ 4
  tails : ∀ v x, tail 8 (P (node v x)) * tail 8 (Q (node v x)) ≤ tail 4 (partner v x)

def rayProduct (f : Velocity → ℝ) (P Q : Projection) : RayField := fun y => f (P y) * f (Q y)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
