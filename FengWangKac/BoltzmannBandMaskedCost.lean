import FengWangKac.BoltzmannBandProjection
import FengWangKac.BoltzmannHighPairs
import FengWangKac.BoltzmannMaskedSquare

/-! # Paying for the masked logarithmic square and projection on the energy sector -/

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

theorem BandBounds.root_le (h : BandBounds W f m δ s B) :
    √m ≤ bandGrowth s m := by
  rw [Real.sqrt_eq_rpow,bandGrowth,mul_comm,← Real.rpow_add_one (one_pos.trans_le h.level).ne']
  exact Real.rpow_le_rpow_of_exponent_le h.level (by linarith only [h.saving.2])

theorem BandBounds.mask_square (h : BandBounds W f m δ s B) (hn : 2 ≤ n)
    (hm : Masks W ζ) (hK : 0 ≤ K) (hv : V ∈ lowEnergy K n) :
    maskedMean ζ (squareGainLog W f) V ≤ (B+4*B*K)*bandGrowth s m * highFraction m V := by
  have hb := h.pos
  have hg := bandGrowth_pos s h.level
  have hz := highFraction_nonneg m V
  have he : maskedMean ζ (squareGainLog W f) V ≤
      B*bandGrowth s m * perParticle (eitherMark m) V +
      B*(m*√m) * perParticle (bothMark m) V := by
    rw [maskedMean,perParticle_sum,perParticle_sum,mul_left_comm (B*bandGrowth s m),
      mul_left_comm (B*(m*√m)),← mul_add,pairs_mul _ (B*bandGrowth s m),
      pairs_mul _ (B*(m*√m)),← pairs_add]
    refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
    have hp : 0 ≤ squareGainLog W f (extract i j V) :=
      integral_nonneg fun σ => mul_nonneg (W.nonneg _) (sq_nonneg _)
    exact (mul_le_of_le_one_left hp ((hm i j hij.ne).range V).2).trans (h.square _)
  rw [eitherMark_mean hn] at he
  have hx := bothMark_energy hn hv (zero_le_one.trans h.level)
  linarith only [he,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B*√m),
    mul_le_mul_of_nonneg_left h.root_le (by positivity : 0 ≤ 4*B*K*highFraction m V)]

theorem BandBounds.proj_mean (h : BandBounds W f m δ s B) (hn : 0 < n)
    (V : Configuration n) :
    -sampleMean (projection W f) V ≤
      (B+B^2)*bandGrowth s m * (highFraction m V + B*bandTail δ m^16) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.proj_loss (V i))
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← count_eq hn] at he
  rw [mul_neg,sampleMean,mul_inv_cancel_left₀ (by positivity : (n:ℝ) ≠ 0),sampleSum]
  linarith only [he]

theorem BandBounds.proj_rare (h : BandBounds W f m δ s B) (hn : 0 < n)
    (hv : V ∈ highRare m (bandQuota δ B m)) :
    -sampleMean (projection W f) V ≤
      (B+B^2)*(1+B)*bandGrowth s m * highFraction m V := by
  have hb := h.pos
  have hg := bandGrowth_pos s h.level
  have hx : bandTail δ m^16 ≤ highFraction m V :=
    (pow_le_pow_of_le_one (bandTail_pos _ _).le (bandTail_le h.decay h.level)
      (by decide : 4 ≤ 16)).trans ((bandQuota_lower h.decay hb.le m).trans hv)
  refine (h.proj_mean hn V).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (B+B^2)*bandGrowth s m*B)]

end FengWangKac.Boltzmann
