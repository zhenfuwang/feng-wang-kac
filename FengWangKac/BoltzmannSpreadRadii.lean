import FengWangKac.BoltzmannSpreadLargeGain

/-! # Loss of a thin boundary layer in each step of the lower bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem radius_grows (hR : 0 ≤ R) (he : ε ≤ 1/16) : R ≤ outer ε R := by
  have hl : 4/3 ≤ √2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by norm_num)]
    norm_num
  unfold outer
  exact le_mul_of_one_le_left hR (by nlinarith)

theorem inside_cap (hR : 1 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hv : ‖v‖ ≤ outer (2*ε) R) : ε ≤ cap (outer ε R) v := by
  have hR' : 0 < R := by linarith
  have hp := hR'.trans_le (radius_grows hR'.le (by linarith : ε ≤ 1/16))
  have ha : 0 ≤ 1-ε := by linarith
  have hb : ‖v‖ ≤ (1-ε) * outer ε R := by
    unfold outer at hv ⊢
    linarith only [hv,mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg ε)) hR'.le]
  have hd : ‖v‖^2/(outer ε R)^2 ≤ 1-ε := by
    rw [div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact le_max_of_le_left (by linarith)

theorem height_limit (hk : K ∈ Ioc (0:ℝ) (1/4)) (hm : m ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (1/32)) (j : ℕ) :
    K*m^2*ε^j ≤ m/4 := by
  have hK := hk.1
  have hl := hm.1
  have hp := pow_le_one₀ he.1.le (by linarith [he.2] : ε ≤ 1) (n := j)
  refine (mul_le_of_le_one_right (by positivity) hp).trans ?_
  have hh : m^2 ≤ m := by nlinarith [hm.2]
  linarith only [mul_le_mul_of_nonneg_right hk.2 (sq_nonneg m),hh]

end Spread

end FengWangKac.Boltzmann
