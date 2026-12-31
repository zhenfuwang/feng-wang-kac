import FengWangKac.BoltzmannHSEwPropagation

/-! # Weighted Sobolev estimate for a Gaussian logarithmic slice

The square root of the weighted density is the original square root
times the linear energy. Its gradient is controlled by the weighted
Fisher information and the conserved energy.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

def root (f : Velocity → ℝ) := linearEnergy * amplitude f

theorem root_c1 (hf : LogSlice f c C a A L) : ContDiff ℝ 1 (root f) :=
  (show ContDiff ℝ 1 linearEnergy from contDiff_const.add (contDiff_norm_sq ℝ)).mul
    (amplitude_c1 hf)

theorem root_square (hf : PositiveDensity f) (v : Velocity) :
    ‖root f v‖^2 = weight v * f v := by
  rw [root,Pi.mul_apply,norm_mul,mul_pow,amplitude_sq hf,Real.norm_of_nonneg
    (linearEnergy_pos _).le,weight_eq]

theorem root_sixth (hf : PositiveDensity f) (v : Velocity) :
    ‖root f v‖^6 = weight v ^ 3 * f v ^ 3 := by
  rw [show 6 = 2*3 by decide,pow_mul,root_square hf,mul_pow]

theorem weight_bracket (v : Velocity) : weight v = bracket v^4 := by
  rw [show 4 = 2*2 by decide,pow_mul,bracket_sq]
  rfl

theorem cube_int (hf : LogSlice f c C a A L) :
    Integrable (fun v => weight v^3 * f v^3) := by
  have hh := Spread.background hf
  refine ((moment_int hf.density hf.bounds (by decide : 0 < 12)).const_mul (C^2)).mono'
    ((weight_continuous.pow 3).mul (hf.continuous.pow 3)).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hh.nonneg v
  have hw := weight_pos v
  rw [Real.norm_of_nonneg (by positivity),pow_succ (f v) 2,weight_bracket,← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hh.bound v) 2) hp)
    (pow_nonneg (bracket_pos v).le _)).trans_eq ?_
  ring

theorem root_bound (hf : LogSlice f c C a A L) (v : Velocity) :
    energyDensity (root f) v ≤
      2 * (weight v * energyDensity (amplitude f) v) + 8 * Relaxation.weight 2 f v := by
  have hm := (amplitude_c1 hf).differentiable le_rfl
  rw [energyDensity,root,fderiv_mul (linear_derivative v).differentiableAt (hm v)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,linear_norm,Real.norm_of_nonneg (linearEnergy_pos v).le]
  have h := sq_nonneg (linearEnergy v * ‖fderiv ℝ (amplitude f) v‖ -
    ‖amplitude f v‖ * (2 * ‖v‖))
  have hp := hf.density.pos v
  rw [weight_eq,energyDensity,Relaxation.weight,bracket_sq]
  have hh := congrArg (· * ‖v‖^2) (amplitude_sq hf.density v)
  dsimp only at hh
  linarith only [h,hp,hh]

theorem root_energy (hf : LogSlice f c C a A L) :
    Expected volume (energyDensity (root f)) (info f / 2 + 8 * Relaxation.moment 2 f) := by
  have h₁ : Expected volume (fun v => weight v * energyDensity (amplitude f) v) (info f / 4) :=
    ⟨weighted_energy_int hf,le_of_eq (by unfold info; ring)⟩
  have h₂ : Expected volume (Relaxation.weight 2 f) (Relaxation.moment 2 f) :=
    ⟨Relaxation.weight_int hf (by decide),le_rfl⟩
  have hi := (h₁.scale zero_le_two).add (h₂.scale (by norm_num : (0:ℝ) ≤ 8))
  refine (hi.mono ?_ (fun v => sq_nonneg _) (root_bound hf)).trans (le_of_eq (by ring))
  exact (((root_c1 hf).continuous_fderiv le_rfl).norm.pow 2).measurable

theorem cubic (hf : LogSlice f c C a A L) :
    Expected volume (fun v => weight v^3 * f v^3)
      (sobolevFactor^6 * (info f / 2 + 8 * Relaxation.moment 2 f)^3) := by
  have hg := root_c1 hf
  have he := root_energy hf
  have hi : Integrable (fun v => ‖root f v‖^2) := by
    simp_rw [root_square hf.density,weight_bracket]
    exact moment_int hf.density hf.bounds (by decide)
  have hj : Integrable (fun v => ‖root f v‖^6) := by
    simp_rw [root_sixth hf.density]
    exact cube_int hf
  have hq := sixth_limit hg hj
  simp_rw [root_sixth hf.density] at hq
  have hm := ((LongTime.energy_limit hg hi he.integrable).pow 3).const_mul (sobolevFactor^6)
  refine ⟨cube_int hf,(le_of_tendsto_of_tendsto hq hm
    (Eventually.of_forall fun j => compact_sobolev (truncated_c1 hg j)
      (truncated_compact _ _))).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun _ => sq_nonneg _) he.le 3) (by positivity)

end FengWangKac.Boltzmann.Fisher.Weighted
