import FengWangKac.BoltzmannLongContinuum
import FengWangKac.BoltzmannDecayContactBound

/-! # A uniform translated moment from mass and the cubic integral -/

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

theorem pow_near (hγ : VerySoft γ) {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) :
    r^γ * r^2 ≤ r^(-1:ℝ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [← Real.rpow_two,← Real.rpow_add hr]
  exact Real.rpow_le_rpow_of_exponent_ge hr hs.le (by linarith [hγ.1])

theorem radial_cost (hγ : VerySoft γ) (z : Velocity) (hy : 0 ≤ r) :
    ‖z‖^γ * (‖z‖^2 * r) ≤ localPower (-2) z + 2*r + r^3 := by
  rw [← mul_assoc]
  by_cases h : ‖z‖ < 1
  · refine (mul_le_mul_of_nonneg_right (pow_near hγ (norm_nonneg _) h) hy).trans ?_
    rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from h),
      show (-2:ℝ) = -1*2 by norm_num,Real.rpow_mul (norm_nonneg _),Real.rpow_two]
    linarith only [sq_nonneg (‖z‖^(-1:ℝ) - r),sq_nonneg (‖z‖^(-1:ℝ)),
      mul_nonneg hy (sq_nonneg (r-1)),hy,mul_nonneg hy (sq_nonneg r)]
  have hu := le_of_not_gt h
  have he : ‖z‖^γ * ‖z‖^2 ≤ 1 := by
    rw [← Real.rpow_two,← Real.rpow_add (zero_lt_one.trans_le hu)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith [hγ.2])
  linarith only [mul_le_of_le_one_left hy he,hy,localPower_nonneg (-2) z,pow_nonneg hy 3]

def moment (B : ℝ) := (∫ z, localPower (-2) z) + 2*1 + B

theorem moment_nonneg (hB : 0 ≤ B) : 0 ≤ moment B :=
  add_nonneg (add_nonneg (integral_nonneg (localPower_nonneg _)) (by norm_num)) hB

theorem spin_moment (hf : Background f L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (v : Velocity) :
    Expected (spinLaw γ) (fun x => x.1^2 * f (partner v x)) (moment B) := by
  have hu : Expected (powerLaw γ) (fun z => ‖z‖^2*f (v-z)) (moment B) := by
    rw [powerLaw_expected]
    have hz : VerySoft (-2) := by norm_num [VerySoft]
    have hi : Expected volume (localPower (-2)) (∫ z, localPower (-2) z) :=
      ⟨hz.localPower_integrable,le_rfl⟩
    have hp : Expected volume (fun z => f (v-z)) 1 :=
      ⟨(integrable_comp_sub_left _ v).mpr hf.expected.integrable,
        by rw [integral_sub_left_eq_self]; exact hf.expected.le⟩
    have hq : Expected volume (fun z => f (v-z)^3) B :=
      ⟨(integrable_comp_sub_left _ v).mpr hB.integrable,
        by rw [integral_sub_left_eq_self (fun z => f z^3)]; exact hB.le⟩
    refine ((hi.add (hp.scale zero_le_two)).add hq).mono
      (by have := hf.continuous; fun_prop) (fun z => ?_) (fun z => radial_cost hγ z (hf.nonneg _))
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf.nonneg _))
  simpa only [spoke_norm,sq_abs,partner] using
    spinLaw_expected γ 0 (by have := hf.continuous; fun_prop) hu

end Spread

end FengWangKac.Boltzmann
