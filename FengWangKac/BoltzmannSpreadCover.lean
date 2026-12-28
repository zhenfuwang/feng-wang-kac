import FengWangKac.BoltzmannSpreadIteration

/-! # Control of the first expanding ball covering a prescribed velocity -/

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

theorem radius_lower (j : ℕ) : (7/8+4*width j)*(√2)^j ≤ radius j := by
  induction j with
  | zero => norm_num [width,radius]
  | succ j ih =>
    rw [radius,width_succ,pow_succ,outer]
    have ht := width_mem j
    have hf : (7/8+4*(width j/2)) ≤ (1-2*width j)*(7/8+4*width j) := by
      linarith only [mul_le_mul_of_nonneg_left ht.2 ht.1.le]
    have hw : 0 ≤ 1-2*width j := by linarith [ht.2]
    linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (√2)^j*√2),
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ √2*(1-2*width j))]

theorem radius_power (j : ℕ) : (2:ℝ)^j ≤ 4*(radius j)^2 := by
  have h := radius_lower j
  have hh : (√2)^j ≤ 2*radius j := by
    have hw := (width_mem j).1
    linarith only [h,mul_nonneg hw.le (by positivity : 0 ≤ (√2)^j),
      show 0 ≤ (√2)^j by positivity]
  have he := pow_le_pow_left₀ (by positivity) hh 2
  rw [← pow_mul,mul_comm j,pow_mul,Real.sq_sqrt (by norm_num)] at he
  linarith only [he]

theorem cover (v : Velocity) :
    ∃ j, ‖v‖ ≤ radius j ∧ (2:ℝ)^j ≤ 1 + 8*‖v‖^2 := by
  have he : ∃ j : ℕ, 4*‖v‖^2 ≤ (2:ℝ)^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4*‖v‖^2) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,hj.le⟩
  let j := Nat.find he
  have hn : 4*‖v‖^2 ≤ (2:ℝ)^j := Nat.find_spec he
  refine ⟨j,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans (radius_one _))]
    linarith only [hn,radius_power j]
  by_cases hj : j = 0
  · rw [hj,pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hm := not_le.mp (Nat.find_min he (show j-1 < j from Nat.sub_lt (Nat.pos_of_ne_zero hj) one_pos))
  have hl : (2:ℝ)^j = (2:ℝ)^(j-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
  linarith only [hl,hm]

end Spread

end FengWangKac.Boltzmann
