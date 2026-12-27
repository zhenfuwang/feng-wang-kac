import FengWangKac.BoltzmannDiagonalZone
import FengWangKac.BoltzmannShellSplit

/-! # Recovering the full shell hypotheses for the diagonal part of a logarithmic profile -/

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

theorem LogSlice.diagonal_input (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (h : SoftPart b γ W K) (hz : InDiagonal W γ)
    (hd : ShellDensity f τ m M) (hg : gainGrowth L (2*L) ≤ softScale m M)
    (hl : 3*L ≤ softScale m M) :
    ShellInput W b f τ m M := by
  have hL := hf.logControl.nonneg
  refine ⟨hd,⟨2*L,fun p σ ha =>
    (hf.log_shift p σ).trans ((hz (p,σ) ha).growth hγ hL σ)⟩,?_,?_⟩
  · intro U hu hx p _
    have hw : ∀ z, U z ≤ full b γ z := fun z => (hu z).trans (h.dominated z)
    have hr := Rate.bounded_of_le h.bounded hu
    by_cases hp : DiagonalZone γ p
    · rw [← angularExcess_eq hf.density hf.continuous hx (hr.integrable p)]
      refine (hf.gain_bound h.folded hw p (fun σ _ => hp.growth hγ hL σ)).trans ?_
      rw [mul_assoc,mul_assoc (softScale m M)]
      have he := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (pairSize_one p) (by decide : 2 ≠ 0)) (angularEnergy_nonneg U p)
      exact mul_le_mul hg ((he.trans (hp.angular h.folded hw)).trans_eq (mul_comm _ _))
        (mul_nonneg (pairSize_pos p).le (angularEnergy_nonneg _ _)) (softScale_nonneg _ _)
    have he (σ) : U (p,σ) = 0 := by
      by_contra hn
      exact hp (hz.mono hu (p,σ) hn)
    simp only [excess,he,zero_mul,integral_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (softScale_nonneg _ _) b.second_pos.le)
      (radialFactor_nonneg _ (speed_nonneg _))
  intro U hu p _
  have hw : ∀ z, U z ≤ full b γ z := fun z => (hu z).trans (h.dominated z)
  by_cases hp : DiagonalZone γ p
  · refine (hf.square_speed_bound h.folded hw p).trans ?_
    calc
      _ = (3*L)^2/2 * (pairSize p^2 * angularEnergy U p) * speed p^2 := by ring
      _ ≤ softScale m M^2/2 * (radialFactor (-3) (speed p)*b.betaTwo) * speed p^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) two_pos.le)
          (hp.angular h.folded hw) (mul_nonneg (sq_nonneg _) (angularEnergy_nonneg U p))
          (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have he (σ) : U (p,σ) = 0 := by
    by_contra hn
    exact hp (hz.mono hu (p,σ) hn)
  simp only [squareGainLog,he,zero_mul,integral_zero,abs_zero]
  have hr := radialFactor_nonneg (-3) (speed_nonneg p)
  have hb := b.second_pos
  positivity

end FengWangKac.Boltzmann
