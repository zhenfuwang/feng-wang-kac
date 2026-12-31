import FengWangKac.BoltzmannHSEnSharp

/-! # An angular localization summable over all dyadic scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

def part (δ θ : ℝ) := θ/(θ+δ)-θ/(θ+2*δ)

theorem part_eq (hd : 0 < δ) (ht : 0 ≤ θ) :
    part δ θ = θ*δ/((θ+δ)*(θ+2*δ)) := by
  unfold part
  field_simp
  ring

theorem part_pos (hd : 0 < δ) (ht : 0 < θ) : 0 < part δ θ := by
  rw [part_eq hd ht.le]
  positivity

theorem part_mem (hd : 0 < δ) (ht : 0 ≤ θ) : part δ θ ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [part_eq hd ht]
    positivity
  unfold part
  apply (sub_le_self _ (by positivity)).trans
  exact (div_le_one (by positivity)).mpr (by linarith)

def windowed (b : Angular) (δ c : ℝ) := part δ (arccos c)*b c

theorem windowed_meas (b : Angular) (δ : ℝ) : Measurable (windowed b δ) := by
  unfold windowed part
  exact Measurable.mul (by fun_prop) b.measurable

theorem windowed_int (b : Angular) (hd : 0 < δ) :
    Integrable (fun σ => secondWeight (windowed b δ) (dot pole σ)) surface := by
  refine (b.second_integrable pole).mono' ((Measurable.mul
    (measurable_const.sub ((measurable_dot pole).pow_const 2))
    ((windowed_meas b δ).comp (measurable_dot pole))).aestronglyMeasurable) ?_
  apply ae_of_all
  intro σ
  have he : secondWeight (windowed b δ) (dot pole σ) =
      part δ (arccos (dot pole σ))*secondWeight b (dot pole σ) := by
    unfold secondWeight windowed
    ring
  have hh := part_mem hd (arccos_nonneg (dot pole σ))
  rw [he,Real.norm_of_nonneg (mul_nonneg hh.1 (b.second_nonneg _ _))]
  exact mul_le_of_le_one_left (b.second_nonneg _ _) hh.2

def windowLaw (hb : b.Folded) (hd : 0 < δ) : Angular where
  value := windowed b δ
  measurable := windowed_meas b δ
  nonneg c := mul_nonneg (part_mem hd (arccos_nonneg c)).1 (b.nonneg c)
  positive := by
    have he (σ : Direction) : secondWeight (windowed b δ) (dot pole σ) =
        part δ (arccos (dot pole σ))*secondWeight b (dot pole σ) := by
      unfold secondWeight windowed
      ring
    have hn (σ : Direction) : 0 ≤ secondWeight (windowed b δ) (dot pole σ) := by
      rw [he]
      exact mul_nonneg (part_mem hd (arccos_nonneg _)).1 (b.second_nonneg _ _)
    by_contra! hh
    have ht := (integral_eq_zero_iff_of_nonneg hn (windowed_int b hd)).mp
      (le_antisymm hh (integral_nonneg hn))
    refine b.second_pos.ne' ((b.second_integral pole).symm.trans
      ((integral_eq_zero_iff_of_nonneg (b.second_nonneg pole) (b.second_integrable pole)).mpr ?_))
    filter_upwards [ht] with σ hs
    rw [he] at hs
    by_cases h : b (dot pole σ) = 0
    · simp [secondWeight,h]
    exact (mul_eq_zero.mp hs).resolve_left (part_pos hd (arccos_pos.mpr (hb _ h).2)).ne'

theorem windowLaw_folded (hb : b.Folded) (hd : 0 < δ) : (windowLaw hb hd).Folded := by
  intro c hc
  apply hb
  intro hz
  apply hc
  change part δ (arccos c)*b c = 0
  rw [hz,mul_zero]

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
