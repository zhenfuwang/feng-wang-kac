import FengWangKac.BoltzmannShortRadial

/-! # Uniform angular square bound for the log-product increment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem angular_shift_square (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (h : ∀ σ, |ζ₀ σ| ≤ B*‖shift p σ‖) :
    (∫ σ, W (p,σ)*(ζ₀ σ)^2 ∂surface) ≤
      (B^2 * radialFactor γ (speed p)) * b.betaTwo := by
  have he (σ) : |(ζ₀ σ)^2| ≤ B^2 * speed p^2 * (1-dot (incoming p) σ) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (h σ) 2
    rw [sq_abs,mul_pow,shift_square] at hu
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [hu,sq_nonneg (ζ₀ σ)]
  exact (le_abs_self _).trans ((angularEnergy_control hb hw (fun σ _ => he σ)).trans
    ((mul_le_mul_of_nonneg_left (angularEnergy_le hb hw p) (sq_nonneg B)).trans_eq
      (mul_assoc _ _ _).symm))

theorem LogSlice.log_square_radial (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    (∫ σ, W (p,σ) * logIncrement f p σ ^ 2 ∂surface) ≤
      9*L^2*b.betaTwo * pairWeight γ p := by
  have hb' := b.second_pos
  rcases le_total (speed p ^ 2) ((pairSize p)⁻¹) with he|he
  · refine (angular_shift_square hb hw (hf.log_speed p)).trans ?_
    rw [mul_pow,mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (radial_log_near hγ he)
      (show 0 ≤ L^2*b.betaTwo by positivity)]
  refine (angular_shift_square hb hw (hf.log_shift p)).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt (pairSize_pos _).le]
  have hp := pairWeight_pos γ p
  linarith only [mul_le_mul_of_nonneg_left (radial_log_far hγ he)
    (show 0 ≤ L^2*b.betaTwo by positivity),show 0 ≤ L^2*b.betaTwo*pairWeight γ p by positivity]

theorem LogSlice.log_square_moment (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    (∫ σ, W (p,σ) * logIncrement f p σ ^ 2 ∂surface) ≤
      36*L^2*b.betaTwo * (softMoment γ p.1 + softMoment γ p.2) := by
  have hb' := b.second_pos
  refine (hf.log_square_radial hγ hb hw p).trans ?_
  exact (mul_le_mul_of_nonneg_left (pairWeight_le hγ p)
    (show 0 ≤ 9*L^2*b.betaTwo by positivity)).trans_eq (by ring)

end FengWangKac.Boltzmann
