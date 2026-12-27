import FengWangKac.BoltzmannBandStatistic
import FengWangKac.BoltzmannBandPointwise

/-! # Uniform entropy budgets for a fixed energy band -/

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

theorem SectorLaw.expected_upper_on (hx : SectorLaw S x) (hF : EntropyPair x (tensorDensity f))
    (h : Expected (ParticleFisher.law x) Z C) (hY : Integrable (fun V => x V * Y V))
    (he : ∀ V ∈ S, Y V ≤ Z V) : expectation x Y ≤ C := by
  have hi : Integrable (fun V => x V * Z V) :=
    ParticleFisher.integrable_law hF.integrable_left hF.nonneg h.integrable
  refine le_trans (b := expectation x Z) (integral_mono_ae hY hi ?_) ?_
  · filter_upwards [hx.nonneg,hx.support] with V hv hs
    by_cases hh : x V = 0
    · simp [hh]
    exact mul_le_mul_of_nonneg_left (he V (hs hh)) hv
  rw [expectation_law hF]
  exact h.le

theorem bandTail_mul (δ m : ℝ) : δ*m*bandTail δ m ≤ 1 := by
  rw [bandTail,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith only [add_one_le_exp (δ*m)]

theorem bandTail_scaled (hd : 0 < δ) (hm : 1 ≤ m) (hg : 1 ≤ bandGrowth s m) :
    bandTail δ m ≤ (1/δ)*m^(-s) := by
  have hp := one_pos.trans_le hm
  unfold bandGrowth at hg
  apply le_of_mul_le_mul_left _ (mul_pos hd hp)
  refine (bandTail_mul δ m).trans (hg.trans_eq ?_)
  field_simp

theorem bandTail_small (hd : 0 < δ) (hm : 1 ≤ m) (hn : 0 < n)
    (he : (n:ℝ)*bandTail δ m^8 ≤ 1) (hF : EntropyPair F (tensorDensity f)) :
    bandTail δ m^16 ≤ (1/(δ*m))*entropyScale F f := by
  have hp := one_pos.trans_le hm
  have ht := bandTail_pos δ m
  have hx : δ*m*bandTail δ m^8 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le (bandTail_le hd hm)
      (by decide : 1 ≤ 8)) (mul_pos hd hp).le).trans
      (by simpa only [pow_one] using bandTail_mul δ m)
  refine le_trans (b := 1/(δ*m) * (n:ℝ)⁻¹) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hF.entropy_nonneg) (by positivity))
  have hh := mul_le_one₀ he (by positivity : 0 ≤ δ*m*bandTail δ m^8) hx
  field_simp
  linarith only [hh]

def bandLargeCost (δ B K : ℝ) :=
  envelopeCost (bandVariance δ B) / δ + bandLoss B K * (1+1/4)/δ

def bandSmallCost (δ B K : ℝ) :=
  (bandLoss B K * (1+exp B) + (B+B^2)*B) / δ

def bandCost (δ B K : ℝ) := bandLargeCost δ B K + bandSmallCost δ B K

theorem bandLargeCost_nonneg (hd : 0 < δ) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    0 ≤ bandLargeCost δ B K := by
  have hx := envelopeCost_pos (bandVariance_nonneg hd hb)
  have hy := bandLoss_nonneg hb hk
  unfold bandLargeCost
  positivity

theorem bandSmallCost_nonneg (hd : 0 < δ) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    0 ≤ bandSmallCost δ B K := by
  have hy := bandLoss_nonneg hb hk
  unfold bandSmallCost
  positivity

theorem bandCost_nonneg (hd : 0 < δ) (hb : 0 ≤ B) (hk : 0 ≤ K) : 0 ≤ bandCost δ B K :=
  add_nonneg (bandLargeCost_nonneg hd hb hk) (bandSmallCost_nonneg hd hb hk)

end FengWangKac.Boltzmann
