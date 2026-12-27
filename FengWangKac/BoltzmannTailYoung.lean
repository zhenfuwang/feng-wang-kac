import FengWangKac.BoltzmannPenaltyIncrement

/-! # A tail test paid by three entropies and a Gaussian exponential moment -/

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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

def largeTail (s a : ℝ) (p : Pair) :=
  exp (-(a/4)*s) * (exp (a/2*linearEnergy p.1) * exp (a/2*linearEnergy p.2))

def largeMultiplier (c C a A : ℝ) := 4*(1+logAmplitude c C+A)/a

theorem largeMultiplier_pos (ha : 0 < a) (hA : 0 < A) (c C : ℝ) :
    0 < largeMultiplier c C a A := by unfold largeMultiplier logAmplitude; positivity

theorem largeTail_pos (s a : ℝ) (p : Pair) : 0 < largeTail s a p :=
  mul_pos (exp_pos _) (mul_pos (exp_pos _) (exp_pos _))

theorem largeTail_lower (ha : 0 < a) (hs : s ≤ pairSize p) :
    exp (a/4 * pairSize p) ≤ largeTail s a p := by
  rw [largeTail,← exp_add,← exp_add,exp_le_exp]
  unfold pairSize linearEnergy energy at *
  linarith only [mul_le_mul_of_nonneg_left hs ha.le,ha]

private theorem tail_young {x y z M B D t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hD : 0 ≤ D) (h₁ : 1 ≤ D*t) (h₂ : M ≤ D*t)
    (h₃ : exp t ≤ B) :
    1+x+y+z*M ≤ D*(ell x 1 + ell y 1 + ell z 1 + 4*B) := by
  have h₄ := Real.add_one_le_exp t
  have he : t+x*t+y*t+z*t ≤ ell x 1 + ell y 1 + ell z 1 + 4*B := by
    linarith only [ell_young hx zero_lt_one t,ell_young hy zero_lt_one t,
      ell_young hz zero_lt_one t,h₃,h₄]
  linarith only [mul_le_mul_of_nonneg_left he hD,h₁,
    mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₁ hy,
    mul_le_mul_of_nonneg_left h₂ hz]

def tailTest (s c C a A : ℝ) (g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  largeMultiplier c C a A * (ell (g₁ p.1) 1 + ell (g₁ p.2) 1 + ell (g₂ p) 1 +
    4 * largeTail s a p)

theorem tailTest_le (h : Profile F hf g₁ g₂) (hg : TwoGaussians f c C a A)
    (hs : s ≤ pairSize p) :
    1 + g₁ p.1 + g₁ p.2 + g₂ p*(logAmplitude c C + A*energy p) ≤
      tailTest s c C a A g₁ g₂ p := by
  have ha := hg.decay
  have hb := hg.exponent
  have he := energy_nonneg p
  have hL : 0 ≤ logAmplitude c C := abs_nonneg _
  have hi : largeMultiplier c C a A * (a/4 * pairSize p) =
      (1+logAmplitude c C+A) * (1+energy p) := by
    rw [largeMultiplier,pairSize]
    field_simp
  refine tail_young (h.na _) (h.na _) (h.nb _)
    (largeMultiplier_pos ha hb c C).le ?_ ?_ (largeTail_lower ha hs)
  · rw [hi]
    nlinarith only [he,hb,hL,mul_nonneg hL he,mul_nonneg hb.le he]
  rw [hi]
  nlinarith only [he,hb,mul_nonneg hL he]

end FengWangKac.Boltzmann
