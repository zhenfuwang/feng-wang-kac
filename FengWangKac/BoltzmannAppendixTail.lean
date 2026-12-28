import FengWangKac.BoltzmannAppendixMixture

/-! # Normalization of the prescribed positive Gaussian tail -/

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

def tailExponent (a : ℝ) (v : Velocity) := -a*‖v‖^2 - 4*log (linearEnergy v)

def tailKernel (a : ℝ) (v : Velocity) := exp (tailExponent a v)

def tailScale (a : ℝ) := (∫ v, tailKernel a v)⁻¹

def tailDensity (a : ℝ) (v : Velocity) := tailScale a * tailKernel a v

theorem tail_formula (a : ℝ) (v : Velocity) :
    tailKernel a v = exp (-a*‖v‖^2) * Decay.tail 8 v := by
  have hp := linearEnergy_pos v
  rw [tailKernel,tailExponent,sub_eq_add_neg,exp_add,exp_neg,Decay.tail,
    show (4:ℝ) * log (linearEnergy v) = log (linearEnergy v ^ 4) by
      rw [Real.log_pow]; norm_num,Real.exp_log (by positivity)]
  rw [show (8:ℕ) = 2*4 from rfl,pow_mul,bracket_sq]
  rfl

theorem tailExponent_smooth (a : ℝ) : ContDiff ℝ 2 (tailExponent a) := by
  have he : ContDiff ℝ 2 linearEnergy := contDiff_const.add (contDiff_id.norm_sq ℝ)
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub
    (contDiff_const.mul (he.log fun v => (linearEnergy_pos v).ne'))

theorem tailKernel_continuous (a : ℝ) : Continuous (tailKernel a) :=
  (tailExponent_smooth a).exp.continuous

theorem tailKernel_anti (h : a ≤ A) (v : Velocity) : tailKernel A v ≤ tailKernel a v :=
  exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right
    (neg_le_neg h) (sq_nonneg _)) le_rfl)

theorem tailKernel_int (ha : 0 ≤ a) : Integrable (tailKernel a) := by
  refine (Decay.tail_int (show 4 ≤ 8 by decide)).mono'
    (tailKernel_continuous a).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ tailKernel a v from (exp_pos _).le)]
  exact (tailKernel_anti ha v).trans_eq (by simp [tail_formula])

theorem tailKernel_mass (ha : 0 ≤ a) : 0 < ∫ v, tailKernel a v :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (tailKernel_continuous a)
    (tailKernel_int ha) (fun _ => (exp_pos _).le) (exp_pos _).ne'

theorem tailScale_pos (ha : 0 ≤ a) : 0 < tailScale a := inv_pos.mpr (tailKernel_mass ha)

theorem tailScale_mono (ha : 0 ≤ a) (h : a ≤ A) : tailScale a ≤ tailScale A := by
  unfold tailScale
  exact inv_anti₀ (tailKernel_mass (ha.trans h))
    (integral_mono (tailKernel_int (ha.trans h)) (tailKernel_int ha) (tailKernel_anti h))

theorem tail_density (ha : 0 ≤ a) : PositiveDensity (tailDensity a) := by
  refine ⟨fun v => mul_pos (tailScale_pos ha) (exp_pos _),?_⟩
  unfold tailDensity
  rw [integral_const_mul,tailScale,inv_mul_cancel₀ (tailKernel_mass ha).ne']

theorem tail_upper (ha : a ∈ Icc (0:ℝ) 1) (v : Velocity) :
    tailDensity a v ≤ bell (tailScale 1) a v := by
  rw [tailDensity,tail_formula]
  exact mul_le_mul (tailScale_mono ha.1 ha.2)
    (mul_le_of_le_one_right (exp_pos _).le (Decay.tail_one _ _))
    (mul_nonneg (exp_pos _).le (Decay.tail_pos _ _).le) (tailScale_pos zero_le_one).le

end Appendix

end FengWangKac.Boltzmann
