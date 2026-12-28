import FengWangKac.BoltzmannAppendixTail

/-! # Uniform logarithmic derivatives of the positive approximation tail -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

def slope (a : ℝ) (v : Velocity) := -(2*a + 8*(linearEnergy v)⁻¹)

theorem energy_derivative (v : Velocity) :
    HasFDerivAt linearEnergy ((2:ℝ) • innerSL ℝ v) v :=
  (Packets.norm_squared_deriv v).const_add 1

theorem slope_derivative (a : ℝ) (v : Velocity) :
    HasFDerivAt (slope a) ((16*(linearEnergy v ^ 2)⁻¹) • innerSL ℝ v) v := by
  have hi := (hasDerivAt_inv (linearEnergy_pos v).ne').comp_hasFDerivAt v (energy_derivative v)
  convert ((hi.const_mul 8).const_add (2*a)).neg using 1
  ext z
  simp
  ring

theorem slope_bound (ha : a ∈ Icc (0:ℝ) 1) (v : Velocity) : |slope a v| ≤ 10 := by
  have he : (linearEnergy v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (linearEnergy_one v)
  have hp := (inv_pos.mpr (linearEnergy_pos v)).le
  unfold slope
  rw [abs_neg,abs_of_nonneg (by linarith [ha.1] : 0 ≤ 2*a+8*(linearEnergy v)⁻¹)]
  linarith [ha.2]

theorem tail_log (ha : 0 ≤ a) :
    logDensity (tailDensity a) = fun v => log (tailScale a) + tailExponent a v := by
  funext v
  simp only [logDensity,tailDensity,tailKernel,
    Real.log_mul (tailScale_pos ha).ne' (exp_pos _).ne',Real.log_exp]

theorem tail_score (ha : 0 ≤ a) :
    fderiv ℝ (logDensity (tailDensity a)) = fun v => slope a v • innerSL ℝ v := by
  rw [tail_log ha]
  funext v
  have h := (((Packets.norm_squared_deriv v).const_mul (-a)).sub
    (((energy_derivative v).log (linearEnergy_pos v).ne').const_mul 4)).const_add
      (log (tailScale a))
  change fderiv ℝ (fun v => log (tailScale a) +
    (-a*‖v‖^2 - 4*Real.log (linearEnergy v))) v = _
  refine h.fderiv.trans ?_
  ext z
  simp [slope]
  ring

theorem tail_hessian (ha : a ∈ Icc (0:ℝ) 1) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (logDensity (tailDensity a))) v‖ ≤ 26 * bracket v^2 := by
  rw [tail_score ha.1]
  refine (Packets.derivative_smul (slope_derivative a v).differentiableAt
    (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).differentiableAt).trans ?_
  have hL : ‖(innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ one_pos.le ?_
    intro y
    rw [one_mul,innerSL_apply_norm]
  have he := linearEnergy_pos v
  have hi := inv_le_one_of_one_le₀ (one_le_pow₀ (linearEnergy_one v) (n := 2))
  rw [ContinuousLinearMap.fderiv,(slope_derivative a v).fderiv,norm_smul,innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity : 0 ≤ 16*(linearEnergy v ^ 2)⁻¹),bracket_sq]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) hL).trans (slope_bound ha v)
  linarith only [h₁,mul_le_mul_of_nonneg_right hi (sq_nonneg ‖v‖),sq_nonneg ‖v‖]

theorem tail_datum (ha : a ∈ Ioc (0:ℝ) 1) : Datum (tailDensity a) (tailScale 1) a 26 := by
  have h := Ioc_subset_Icc_self ha
  refine ⟨tail_density ha.1.le,contDiff_const.mul (tailExponent_smooth a).exp,
    tailScale_pos zero_le_one,ha.1,by norm_num,tail_upper h,fun v => ?_,tail_hessian h⟩
  rw [tail_score ha.1.le,norm_smul,Real.norm_eq_abs,innerSL_apply_norm]
  exact mul_le_mul ((slope_bound h v).trans (by norm_num)) (norm_le_bracket v)
    (norm_nonneg _) (by norm_num)

end Appendix

end FengWangKac.Boltzmann
