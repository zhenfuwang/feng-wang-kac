import FengWangKac.BoltzmannBandBounds

/-! # Invariant masks and entropy production for rates with bounded logarithmic increments -/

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

theorem Masks.square (hm : Masks W ζ) (hw : W.pair.Bounded K) (hf : PositiveDensity f)
    (ha : ActiveLog W f) (hn : 2 ≤ n) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hi : FiniteProduction W F f k) :
    expectation F (maskedMean ζ (excess W f)) - maskedDissipation W F f ζ ≤
      expectation F (maskedMean ζ (squareGainLog W f)) := by
  have hu := hm.mean (F := F) (U := excess W f) fun i j hij =>
    excess_integrable hf hij (hi.pair i j hij).excess
  have hv := hm.mean (F := F) (U := squareGainLog W f) fun _ _ hij =>
    ha.square_integrable hf hw hij hF
  rw [hu.2,hv.2,maskedDissipation,← mul_sub,← pairs_sub]
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
  rw [dif_pos hij.ne]
  have hq := ha.square_finite hf hw hij.ne hF
  have hb := hm i j hij.ne
  have ht := hi.pair i j hij.ne
  have he := hb.dissipation ht hp (tensorDensity_pos hf.pos) hq
  rw [hb.pair_integral ht.excess (excessPair_integral hf W F hij.ne),
    hb.pair_integral hq (squareGainLog_integral hf W F hij.ne)] at he
  exact he

def maskedUpper (ζ : Fin n → Fin n → Configuration n → ℝ)
    (W : Rate) (f : Velocity → ℝ) (V : Configuration n) :=
  remainderStat ζ W f V + maskedMean ζ (squareGainLog W f) V

theorem Masks.upper (hm : Masks W ζ) (hw : W.pair.Bounded K) (hf : PositiveDensity f)
    (ha : ActiveLog W f) (hn : 2 ≤ n) (hF : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hs : ExchangeableDensity F) (hi : FiniteProduction W F f k) :
    Integrable (fun V => F V * maskedUpper ζ W f V) ∧
    production W F f k ≤ expectation F (maskedUpper ζ W f) := by
  have hu := hm.mean (F := F) (U := excess W f) fun i j hij =>
    excess_integrable hf hij (hi.pair i j hij).excess
  have hq := hm.mean (F := F) (U := squareGainLog W f) fun _ _ hij =>
    ha.square_integrable hf hw hij hF
  have hv : Integrable (fun V => F V * perParticle (centered W f) V) := by
    simp only [perParticle,mul_left_comm (F _) (n:ℝ)⁻¹]
    exact (hi.centered_sum hf hn hs).1.const_mul _
  have he : expectation F (maskedUpper ζ W f) =
      expectation F (perParticle (centered W f)) - expectation F (maskedMean ζ (excess W f)) +
      expectation F (maskedMean ζ (squareGainLog W f)) := by
    have hx : Integrable (fun V => F V * perParticle (centered W f) V -
        F V * maskedMean ζ (excess W f) V) := hv.sub hu.1
    simp only [expectation,maskedUpper,remainderStat,mul_add,mul_sub,
      integral_add hx hq.1,integral_sub hv hu.1]
  constructor
  · simp only [maskedUpper,remainderStat,mul_add,mul_sub]
    exact (hv.sub hu.1).add hq.1
  rw [he,perParticle_expectation,entropy_identity hn hf hs hi]
  linarith only [hm.square hw hf ha hn hF hp hi,hm.dissipation_le hn hf hi hp]

end FengWangKac.Boltzmann
