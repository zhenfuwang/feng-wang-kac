import FengWangKac.BoltzmannScorePowerTime

/-! # Differentiating a weighted fractional power of the density -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScoreSobolev
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow
open ScorePower
open scoped NNReal

def root (p : ℝ) (f : Velocity → ℝ) (v : Velocity) := exp (p⁻¹*logDensity f v)

def weighted (k : ℕ) (p : ℝ) (f : Velocity → ℝ) := PowerWeight.weight k * root p f

theorem root_pos (p : ℝ) (f : Velocity → ℝ) (v : Velocity) : 0 < root p f v := exp_pos _

theorem root_c1 (hf : LogSlice f c C a A L) (p : ℝ) :
    ContDiff ℝ 1 (root p f) := (contDiff_const.mul (log_c1 hf.logControl)).exp

theorem root_power (hf : PositiveDensity f) (hp : 0 < p) (v : Velocity) :
    root p f v ^ p = f v := by
  rw [root,← Real.exp_mul,logDensity,mul_comm p⁻¹, mul_assoc,
    inv_mul_cancel₀ hp.ne',mul_one,Real.exp_log (hf.pos v)]

theorem root_deriv (hf : LogSlice f c C a A L) (hp : 1 ≤ p) (v : Velocity) :
    ‖fderiv ℝ (root p f) v‖ ≤ root p f v * magnitude f v := by
  have hd := (((hf.logControl.diff v).hasFDerivAt).const_mul p⁻¹).exp
  unfold root
  rw [hd.fderiv,norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp)),magnitude,Fisher.score_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp))
    (exp_pos _).le

theorem weighted_pos (k : ℕ) (p : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    0 < weighted k p f v := mul_pos (PowerWeight.weight_pos k _) (root_pos _ _ _)

theorem weighted_c1 (hf : LogSlice f c C a A L) (k : ℕ) (p : ℝ) :
    ContDiff ℝ 1 (weighted k p f) :=
  (show ContDiff ℝ 1 (PowerWeight.weight k) from
    (contDiff_const.add (contDiff_norm_sq ℝ)).pow (k+1)).mul (root_c1 hf p)

theorem weighted_deriv (hf : LogSlice f c C a A L) (hp : 1 ≤ p) (k : ℕ) (v : Velocity) :
    ‖fderiv ℝ (weighted k p f) v‖ ≤ weighted k p f v *
      (magnitude f v + 2*PowerWeight.degree k) := by
  have hw := PowerWeight.weight_pos k v
  have hr := root_pos p f v
  rw [weighted,fderiv_mul (PowerWeight.weight_diff k v)
    ((root_c1 hf p).differentiable le_rfl v),Pi.mul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.le,Real.norm_of_nonneg hr.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left (root_deriv hf hp v) hw.le)
    (mul_le_mul_of_nonneg_left (PowerWeight.weight_norm k v) hr.le)).trans ?_
  exact le_of_eq (by ring)

theorem cut_deriv (hf : LogSlice f c C a A L) (hp : 1 ≤ p)
    (hb : ∀ R : ℝ, 0 < R → ∀ v : Velocity, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (k n : ℕ) (v : Velocity) :
    ‖fderiv ℝ (truncated n (weighted k p f)) v‖ ≤
      weighted k p f v * (magnitude f v + (2*PowerWeight.degree k+B)) := by
  have hw := weighted_pos k p f v
  rw [truncated_derivative (weighted_c1 hf k p)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.le,Sharp.First.cutoff,
    Real.norm_of_nonneg (fluxCutoff_nonneg _ _)]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _)).trans
    (weighted_deriv hf hp k v)) (mul_le_mul_of_nonneg_left (hb _ (by positivity) _) hw.le)).trans ?_
  exact le_of_eq (by ring)

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
