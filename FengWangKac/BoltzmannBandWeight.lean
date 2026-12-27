import FengWangKac.BoltzmannBandProjection

/-! # A single-particle weight for the square of the rescaled centered kernel -/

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

def bandSquareFactor (B : ℝ) := (2*B)^2 * (2+B)

def bandWeight (δ B m : ℝ) (v : Velocity) :=
  bandSquareFactor B / bandTail δ m^4 * (highMark m v + B*bandTail δ m^4)

def bandVariance (δ B : ℝ) := bandSquareFactor B * (2*quotaFactor δ B + 2*B)

theorem bandVariance_nonneg (hd : 0 < δ) (hb : 0 ≤ B) : 0 ≤ bandVariance δ B := by
  unfold bandVariance bandSquareFactor quotaFactor
  positivity

theorem BandBounds.weight (h : BandBounds W f m δ s B) (p : Pair) :
    ((bandTail δ m)⁻¹ * centered W f p)^2 ≤ bandWeight δ B m p.1 + bandWeight δ B m p.2 := by
  have ht := bandTail_pos δ m
  have hu := bandTail_le h.decay h.level
  have hb := h.pos
  let x := eitherMark m p + B * bandTail δ m^16
  have hp : 0 ≤ x := add_nonneg (eitherMark_nonneg _ _) (by positivity)
  have hx : x ≤ 2+B := add_le_add (by
    unfold eitherMark
    linarith only [(highMark_range m p.1).2,(highMark_range m p.2).2])
    (mul_le_of_le_one_right hb.le (pow_le_one₀ ht.le hu))
  have he : x ≤ (highMark m p.1 + B*bandTail δ m^4) +
      (highMark m p.2 + B*bandTail δ m^4) := by
    unfold x eitherMark
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le hu (by decide : 4 ≤ 16)) hb.le,
      show 0 ≤ B*bandTail δ m^4 by positivity]
  have hy := mul_le_mul hx he hp (by positivity)
  rw [mul_pow,← sq_abs (centered W f p)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h.centered_abs p) 2)
    (sq_nonneg _)).trans ?_
  rw [show (bandTail δ m)⁻¹^2 * (2*B/bandTail δ m*x)^2 =
    ((2*B)^2/bandTail δ m^4)*(x*x) by field_simp]
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (2*B)^2/bandTail δ m^4)).trans_eq ?_
  unfold bandWeight bandSquareFactor
  ring

theorem BandBounds.mean_weight (h : BandBounds W f m δ s B) :
    Expected (h.density.law : Measure Velocity) (bandWeight δ B m) (bandVariance δ B) := by
  have ht := bandTail_pos δ m
  have hu := bandTail_le h.decay h.level
  have hb := h.pos
  have hc : 0 ≤ bandSquareFactor B := by unfold bandSquareFactor; positivity
  have hq := quotaFactor_one h.decay hb.le
  refine ((h.tail.add (Expected.const _ (B*bandTail δ m^4))).scale
    (div_nonneg hc (by positivity : 0 ≤ bandTail δ m^4))).trans ?_
  rw [bandVariance,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le hu (by decide : 4 ≤ 16)) hb.le,
    mul_nonneg (zero_le_one.trans hq) (show 0 ≤ bandTail δ m^4 by positivity)]

theorem BandBounds.sample_weight (h : BandBounds W f m δ s B) (hn : 0 < n)
    (hv : V ∈ highGood m (bandQuota δ B m)) :
    ∑ i, bandWeight δ B m (V i) ≤ bandVariance δ B * n := by
  have ht := bandTail_pos δ m
  have hb := h.pos
  have hc : 0 ≤ bandSquareFactor B := by unfold bandSquareFactor; positivity
  have he : highFraction m V ≤ 2*(quotaFactor δ B * bandTail δ m^4) := hv
  simp only [bandWeight,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← count_eq hn]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n)) le_rfl)
    (div_nonneg hc (by positivity : 0 ≤ bandTail δ m^4))).trans ?_
  unfold bandVariance
  field_simp
  nlinarith [show 0 ≤ bandSquareFactor B * B by positivity]

end FengWangKac.Boltzmann
