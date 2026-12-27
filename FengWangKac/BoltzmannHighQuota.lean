import FengWangKac.BoltzmannHighCount

/-! # A threshold for the high-energy fraction and its exponential discount -/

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

def quotaFactor (δ B : ℝ) := 1 + 4*B/δ

def bandQuota (δ B m : ℝ) := quotaFactor δ B * bandTail δ m ^ 4

def highRare (m τ : ℝ) : Set (Configuration n) := {V | τ ≤ highFraction m V}

def highGood (m τ : ℝ) : Set (Configuration n) := {V | highFraction m V ≤ 2*τ}

theorem highRare_measurable (m τ : ℝ) : MeasurableSet (highRare (n := n) m τ) :=
  measurableSet_le measurable_const (measurable_highFraction m)

theorem highGood_measurable (m τ : ℝ) : MeasurableSet (highGood (n := n) m τ) :=
  measurableSet_le (measurable_highFraction m) measurable_const

theorem quotaFactor_one (hδ : 0 < δ) (hB : 0 ≤ B) : 1 ≤ quotaFactor δ B :=
  le_add_of_nonneg_right (by positivity)

theorem bandQuota_lower (hδ : 0 < δ) (hB : 0 ≤ B) (m : ℝ) :
    bandTail δ m ^ 4 ≤ bandQuota δ B m :=
  le_mul_of_one_le_left (by positivity) (quotaFactor_one hδ hB)

theorem bandQuota_pos (hδ : 0 < δ) (hB : 0 ≤ B) (m : ℝ) : 0 < bandQuota δ B m :=
  (pow_pos (bandTail_pos _ _) _).trans_le (bandQuota_lower hδ hB m)

theorem BandBounds.discount (h : BandBounds W f m δ s B) (he : 1 ≤ (n:ℝ)*bandTail δ m^8) :
    exp (-(δ*m*(n*bandQuota δ B m))) * exp (n*(B*bandTail δ m^14)) ≤ 1/4 := by
  have hd := h.decay
  have hm := h.level
  have hb := h.pos
  have ht := bandTail_pos δ m
  have hu := bandTail_le hd hm
  have hl : 4*B*bandTail δ m^4 ≤ δ*m*bandQuota δ B m := by
    rw [bandQuota,quotaFactor]
    calc
      _ = δ * (4*B/δ * bandTail δ m^4) := by field_simp
      _ ≤ _ := by
        gcongr
        · exact le_mul_of_one_le_right hd.le hm
        · exact le_add_of_nonneg_left zero_le_one
  have hx : 1 ≤ (n:ℝ)*(B*bandTail δ m^4) := he.trans (by
    gcongr
    exact (pow_le_pow_of_le_one ht.le hu (by decide : 4 ≤ 8)).trans
      (le_mul_of_one_le_left (by positivity) h.amplitude))
  have hy := pow_le_pow_of_le_one ht.le hu (by decide : 4 ≤ 14)
  have hz : 3 ≤ δ*m*(n*bandQuota δ B m) - n*(B*bandTail δ m^14) := by
    linarith only [hx,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ (n:ℝ)*B by positivity)]
  rw [← exp_add,add_comm,← sub_eq_add_neg,← neg_sub,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith only [hz]) (add_one_le_exp _))

end FengWangKac.Boltzmann
