import FengWangKac.BoltzmannMasks

/-! # Summing the weighted dissipation estimate and isolating the remaining statistic -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def perParticle (U : Pair → ℝ) (V : Configuration n) :=
  (n:ℝ)⁻¹ * pairAverage U V

theorem perParticle_centered (hn : 2 ≤ n) (W : Rate) (f : Velocity → ℝ)
    (V : Configuration n) :
    perParticle (centered W f) V =
      perParticle (excess W f) V - sampleMean (projection W f) V := by
  rw [perParticle,pairAverage_centered hn,mul_sub]
  rfl

theorem perParticle_expectation (F : Configuration n → ℝ) (U : Pair → ℝ) :
    expectation F (perParticle U) = (n:ℝ)⁻¹ * ∫ V, F V * pairAverage U V := by
  simp only [expectation,perParticle,mul_left_comm (F _) (n:ℝ)⁻¹,integral_const_mul]

/-- The masked production lemma with the masked dissipation on its left. -/
theorem SoftPart.mask_of_input (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : ρ ≤ 1) (hn : 2 ≤ n)
    (hm : Masks W β) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hi : FiniteProduction W F f k) :
    expectation F (maskedMean β (excess W f)) - maskedDissipation W F f β ≤
      gainConstant m L b.betaTwo * ρ * expectation F (maskedMean β (closePair ρ)) := by
  have hu := hm.mean (F := F) (U := excess W f) fun i j hij =>
    excess_integrable hf.density hij (hi.pair i j hij).excess
  have hv := hm.mean (F := F) (U := closePair ρ) fun i j _ => closePair_integrable hF ρ i j
  rw [hu.2,hv.2,maskedDissipation,← mul_sub,mul_left_comm (gainConstant _ _ _ * ρ),
    pairs_mul _ (gainConstant _ _ _ * ρ),← pairs_sub]
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
  rw [dif_pos hij.ne]
  exact h.mask_pair_of_input hW hf hr hij.ne (hm i j hij.ne) hF hp (hi.pair i j hij.ne)

def remainderStat (β : Fin n → Fin n → Configuration n → ℝ)
    (W : Rate) (f : Velocity → ℝ) (V : Configuration n) :=
  perParticle (centered W f) V - maskedMean β (excess W f) V

theorem SoftPart.masked_production_of_input (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : ρ ≤ 1) (hn : 2 ≤ n)
    (hm : Masks W β) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hs : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    Integrable (fun V => F V * remainderStat β W f V) ∧
    production W F f k ≤ expectation F (remainderStat β W f) +
      gainConstant m L b.betaTwo * ρ * expectation F (maskedMean β (closePair ρ)) := by
  have hu := hm.mean (F := F) (U := excess W f) fun i j hij =>
    excess_integrable hf.density hij (hi.pair i j hij).excess
  have hv : Integrable (fun V => F V * perParticle (centered W f) V) := by
    simp only [perParticle,mul_left_comm (F _) (n:ℝ)⁻¹]
    exact (hi.centered_sum hf.density hn hs).1.const_mul _
  have he : expectation F (remainderStat β W f) = expectation F (perParticle (centered W f)) -
      expectation F (maskedMean β (excess W f)) := by
    simp only [expectation,remainderStat,mul_sub,integral_sub hv hu.1]
  constructor
  · simp only [remainderStat,mul_sub]
    exact hv.sub hu.1
  rw [he,perParticle_expectation,entropy_identity hn hf.density hs hi]
  linarith only [h.mask_of_input hW hf hr hn hm hF hp hi,hm.dissipation_le hn hf.density hi hp]

theorem SoftPart.mask (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : ρ ≤ 1) (hn : 2 ≤ n)
    (hm : Masks W β) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hi : FiniteProduction W F f k) :
    expectation F (maskedMean β (excess W f)) - maskedDissipation W F f β ≤
      gainConstant m L b.betaTwo * ρ * expectation F (maskedMean β (closePair ρ)) :=
  SoftPart.mask_of_input h hW (hf.shellInput h) hr hn hm hF hp hi

theorem SoftPart.masked_production (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : ρ ≤ 1) (hn : 2 ≤ n)
    (hm : Masks W β) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hs : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    Integrable (fun V => F V * remainderStat β W f V) ∧
    production W F f k ≤ expectation F (remainderStat β W f) +
      gainConstant m L b.betaTwo * ρ * expectation F (maskedMean β (closePair ρ)) :=
  SoftPart.masked_production_of_input h hW (hf.shellInput h) hr hn hm hF hp hs hi

end FengWangKac.Boltzmann
