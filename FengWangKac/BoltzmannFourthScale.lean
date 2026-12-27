import FengWangKac.BoltzmannSectionPenalty

/-! # Linearizing the mutual information cost at the original particle count -/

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
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def fourthScale (K c C a A : ℝ) :=
  K * (10 + 4 * largeMultiplier c C a A * (1 + linearMoment C a ^ 2))

theorem fourthScale_nonneg (hK : 0 ≤ K) (ha : 0 < a) (hA : 0 < A) (c C : ℝ) :
    0 ≤ fourthScale K c C a A := by
  have hp := largeMultiplier_pos ha hA c C
  unfold fourthScale
  positivity

private theorem scale_fourth {x I r t D y : ℝ} (hx : 0 ≤ x) (hi : 0 ≤ I)
    (hr : 1 ≤ r) (ht : 0 ≤ t) (hD : 0 ≤ D) :
    3*(I+2*x) + 2*√I + 4*x + D * (x+x+(I+2*x)+4*(t*y^2)) ≤
      (10+4*D*(1+y^2)) * (x+r*I+1/r+t) := by
  have hp := one_pos.trans_le hr
  have hu : 2*√I ≤ r*I+1/r := by
    rw [add_comm (r*I),← sub_le_iff_le_add,le_div_iff₀ hp]
    have he : (r*√I)^2 = r^2*I := by rw [mul_pow,sq_sqrt hi]
    linarith only [he,sq_nonneg (r*√I-1)]
  have hv := mul_le_mul_of_nonneg_right hr hi
  have hw : 0 ≤ 1/r := by positivity
  have h₁ : 3*(I+2*x) + 2*√I + 4*x ≤ 10 * (x+r*I+1/r+t) := by
    linarith only [hu,hv,hi,ht,hw]
  have h₂ : x+x+(I+2*x)+4*(t*y^2) ≤ 4*(1+y^2)*(x+r*I+1/r+t) := by
    linarith only [hv,hi,ht,hw,mul_nonneg (sq_nonneg y)
      (show 0 ≤ x+r*I+1/r by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hD]

theorem Profile.fourth_cost (h : Profile F hf g₁ g₂) (hw : W.pair.Bounded K)
    (hg : TwoGaussians f c C a A) (s : ℝ) (hr : 1 ≤ r) :
    fourthCost K s c C a A F f ≤ fourthScale K c C a A *
      (blockD F f 1 + r*pairExcess F f + 1/r + exp (-(a/4)*s)) := by
  have hx := blockD_nonneg h.particle hf (show 1 ≤ n by have := h.count; omega)
  have he : blockD F f 2 = pairExcess F f + 2 * blockD F f 1 := by
    unfold pairExcess
    ring
  rw [fourthCost,fourthScale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw.nonneg
  rw [incomingBound,tailCost,he,show ((1:ℝ)/4)⁻¹-1 = 3 by norm_num]
  exact scale_fourth hx h.info_nonneg hr (exp_pos _).le
    (largeMultiplier_pos hg.decay hg.exponent _ _).le

theorem Profile.coarse_cost (h : Profile F hf g₁ g₂) (he : ExchangeableDensity F)
    (hw : W.pair.Bounded K) (hg : TwoGaussians f c C a A) :
    fourthCost K 0 c C a A F f ≤
      fourthScale K c C a A * (totalEntropy F (tensorDensity f)+2) := by
  refine (h.fourth_cost hw hg 0 (r := 1) le_rfl).trans ?_
  apply mul_le_mul_of_nonneg_left _ (fourthScale_nonneg hw.nonneg hg.decay hg.exponent _ _)
  have hx := blockD_nonneg h.particle hf (show 1 ≤ n by have := h.count; omega)
  rw [mul_zero,exp_zero,pairExcess]
  linarith only [hx,blockD_le_full he h.particle hf h.count]

end FengWangKac.Boltzmann
