import FengWangKac.BoltzmannSpreadCover

/-! # Exponential height control along the expanding sequence of balls -/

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

theorem log_width (j : ℕ) : log (width j) = -((j:ℝ)+5)*log 2 := by
  rw [width,log_div (by positivity) (by norm_num),log_pow,one_div,log_inv,
    show (32:ℝ) = 2^5 by norm_num,log_pow]
  push_cast
  ring

theorem log_step (hK : K ∈ Ioc (0:ℝ) (1/4)) (hm : m ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    log (height K m (j+1)) =
      log K + 2*log (height K m j) - 6*((j:ℝ)+5)*log 2 := by
  have hp := hK.1
  have hh := (height_mem hK hm j).1
  have hw := (width_mem j).1
  rw [height,log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),
    log_pow,log_pow,log_width]
  push_cast
  ring

theorem height_lower (hK : K ∈ Ioc (0:ℝ) (1/4)) (hm : m ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∀ j : ℕ, exp (-C*2^j) ≤ height K m j := by
  let D := 1+6*log 2-log K
  let C := D*6-log m
  have hk := Real.log_nonpos hK.1.le (by linarith [hK.2] : K ≤ 1)
  have hD : 0 < D := by
    unfold D
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hC : 0 < C := by
    unfold C
    linarith [Real.log_nonpos hm.1.le hm.2]
  refine ⟨C,hC,fun j => ?_⟩
  rw [← Real.le_log_iff_exp_le (height_mem hK hm j).1]
  suffices hi : -C*2^j+D*((j:ℝ)+6) ≤ log (height K m j) from
    (le_add_of_nonneg_right (by positivity)).trans hi
  induction j with
  | zero => rw [height]; unfold C; norm_num
  | succ j ih =>
    rw [log_step hK hm,pow_succ]
    push_cast
    have hn : 0 ≤ (j:ℝ) := by positivity
    have he : D*((j:ℝ)+5) ≥ 6*((j:ℝ)+5)*log 2 - log K := by
      unfold D
      linarith only [hk,hn,mul_nonpos_of_nonneg_of_nonpos hn hk]
    linarith only [he,ih]

end Spread

end FengWangKac.Boltzmann
