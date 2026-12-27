import FengWangKac.BoltzmannBandMaskedCost

/-! # The cost of deleting two labels is absorbed by the high-energy tail -/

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

theorem mask_price_either (hn : 2 ≤ n) (hD : 0 ≤ D)
    (hb : ∀ i j, c - ζ i j V ∈ Icc 0 D) (hj : ∀ p, |J p| ≤ A * eitherMark m p) :
    |c * perParticle J V - maskedMean ζ J V| ≤ D * A * perParticle (eitherMark m) V := by
  rw [perParticle_sum,maskedMean,mul_left_comm c,← mul_sub,abs_mul,
    abs_of_pos (normalization_pos hn),perParticle_sum,mul_left_comm (D*A)]
  apply mul_le_mul_of_nonneg_left _ (normalization_pos hn).le
  rw [pairs_mul _ c,← pairs_sub,pairs_mul _ (D*A),← Real.norm_eq_abs]
  apply pairs_norm
  intro i j _
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hb i j).1,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hb i j).2 (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hj _) hD)


theorem BandBounds.price_factor (h : BandBounds W f m δ s B) (hn : 0 < n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) :
    2/((n:ℝ)*bandQuota δ B m) * (B/bandTail δ m) ≤ 2*B := by
  have ht := bandTail_pos δ m
  have hb := h.pos
  have hq := bandQuota_pos h.decay hb.le m
  have hx : 1 ≤ (n:ℝ)*(bandQuota δ B m * bandTail δ m) := by
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (pow_le_pow_of_le_one ht.le (bandTail_le h.decay h.level)
      (by decide : 5 ≤ 8)).trans ?_
    rw [show bandTail δ m^5 = bandTail δ m^4*bandTail δ m by ring]
    exact mul_le_mul_of_nonneg_right (bandQuota_lower h.decay hb.le _) ht.le
  field_simp
  linarith only [hx]

theorem BandBounds.price (h : BandBounds W f m δ s B) (hn : 2 ≤ n)
    (he : 1 ≤ (n:ℝ)*bandTail δ m^8) (hv : V ∈ highRare m (bandQuota δ B m)) :
    highWeight m (bandQuota δ B m) V * perParticle (excess W f) V -
      maskedMean (highMask m (bandQuota δ B m)) (excess W f) V ≤
        2*B*bandGrowth s m * highFraction m V := by
  have hq := bandQuota_pos h.decay h.pos.le m
  have hh (i j : Fin n) := high_price hq m V i j
  simp_rw [indicator_of_mem hv] at hh
  refine (le_abs_self _).trans ((mask_price_either hn (by positivity) hh h.kernel).trans ?_)
  rw [eitherMark_mean hn]
  exact mul_le_mul_of_nonneg_right ((h.price_factor (by omega) he).trans
    (le_mul_of_one_le_right (mul_nonneg two_pos.le h.pos.le) h.growth)) (highFraction_nonneg _ _)

def bandLoss (B K : ℝ) := 2*B + (B+B^2)*(1+B) + (B+4*B*K)

theorem bandLoss_nonneg (hb : 0 ≤ B) (hk : 0 ≤ K) : 0 ≤ bandLoss B K := by
  unfold bandLoss
  positivity

theorem weighted_remainder (hn : 2 ≤ n) (ζ : Fin n → Fin n → Configuration n → ℝ)
    (W : Rate) (f : Velocity → ℝ) (V : Configuration n) (c : ℝ) :
    remainderStat ζ W f V =
      (1-c)*perParticle (centered W f) V +
      (c*perParticle (excess W f) V - maskedMean ζ (excess W f) V) +
      c*(-sampleMean (projection W f) V) := by
  rw [remainderStat,perParticle_centered hn]
  ring

end FengWangKac.Boltzmann
