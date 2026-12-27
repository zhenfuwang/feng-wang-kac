import FengWangKac.BoltzmannTailTest

/-! # The outgoing test on the low-energy region and its reversible tail correction -/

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

theorem low_log_test {X Y x y u v C : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < u → 0 < v) (hc : localCost (1/4) x y u ≤ C) :
    X*u*log (v/u) - (x+y)*(Y-X) ≤
      X*C + (fourthPower u - (x+y))*Y + (fourthPower v * X - fourthPower u * Y) := by
  have h₁ := log_power_young hu hv hp (by norm_num : (0:ℝ) < 1/4)
  rw [powerTest_quarter hv] at h₁
  have h₂ := (cost_step x y u (1/4)).trans hc
  linarith only [mul_le_mul_of_nonneg_left h₁ hX,mul_le_mul_of_nonneg_left h₂ hX]

theorem high_log_test {X Y x y u v M C : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u → 0 < v)
    (hm : -log (Y/X) ≤ M) (hc : 1+x+y+u*M ≤ C) :
    X*u*log (v/u) - (x+y)*(Y-X) ≤
      X*C + (-1 - (x+y))*Y + ((-1 * X + Y*v) - (-1 * Y + X*u)) := by
  have he : X*u*log (v/u) ≤ Y*v-X*u + X*u*M := by
    rcases hu.eq_or_lt with hz|hz
    · simp only [← hz,mul_zero,zero_mul,sub_zero,add_zero]
      exact mul_nonneg hY.le hv
    have hy := hp hz
    have hq := log_le_sub_one_of_pos (div_pos (mul_pos hY hy) (mul_pos hX hz))
    have hh := mul_le_mul_of_nonneg_left hq (mul_pos hX hz).le
    rw [mul_sub,mul_div_cancel₀ _ (mul_pos hX hz).ne',
      mul_div_mul_comm,log_mul (div_pos hY hX).ne' (div_pos hy hz).ne'] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hm (mul_pos hX hz).le]
  linarith only [he,mul_le_mul_of_nonneg_left hc hX.le]

def fourthTest (s : ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  if pairSize p ≤ s then fourthPower (g₂ p) else -1

def fourthDebit (s : ℝ) (g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  fourthTest s g₂ p - (g₁ p.1 + g₁ p.2)

def tailDensity (s : ℝ) (f : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  if pairSize p ≤ s then 0 else pairDensity f g₂ p

def reversalTest (s : ℝ) (f : Velocity → ℝ) (g₂ : Pair → ℝ) (z : Event) :=
  fourthTest s g₂ (before z) * outgoingMass f z + tailDensity s f g₂ (before z)

theorem Profile.fourth_flux (h : Profile F hf g₁ g₂) (hg : TwoGaussians f c C a A) (s : ℝ)
    (z : Event) (hz : 0 < g₂ (before z) → 0 < g₂ (after z)) :
    conditionalFlux f g₁ g₂ z ≤
      incomingMass f z * incomingFourth s c C a A g₁ g₂ (before z) +
      fourthDebit s g₁ g₂ (before z) * outgoingMass f z +
      (reversalTest s f g₂ (reversal z) - reversalTest s f g₂ z) := by
  have hx : 0 < incomingMass f z := product_pos hf _
  have hy : 0 < outgoingMass f z := product_pos hf _
  have he : pairSize (after z) = pairSize (before z) := pairSize_outgoing _ _
  rw [conditionalFlux_ratio hf,reversalTest,reversalTest,before_reverse,
    show outgoingMass f (reversal z) = incomingMass f z by
      rw [outgoingMass,after_reverse]; rfl]
  by_cases hs : pairSize (before z) ≤ s
  · simp only [fourthDebit,fourthTest,tailDensity,he,if_pos hs,add_zero]
    exact low_log_test hx.le (h.nb _) (h.nb _) hz (le_add_of_nonneg_right (h.tail_nonneg hg s _))
  simp only [fourthDebit,fourthTest,tailDensity,he,if_neg hs,pairDensity]
  exact high_log_test hx hy (h.nb _) (h.nb _) hz (hg.negative_log_gain hf z)
    ((tailTest_le h hg (le_of_not_ge hs)).trans (le_add_of_nonneg_left
      (h.cost_nonneg (by norm_num : (0:ℝ) < 1/4) (by norm_num) _)))

end FengWangKac.Boltzmann
