import FengWangKac.KacFisherPropagationDirection
import FengWangKac.KacFisherPropagationEnergy

/-!
# The regularized pair operator in the original coordinates

The physical angular vector field acts at twice the speed of the
rotation of the half-difference. Consequently the regularized kernel
multiplying the squared physical fields is the relative rate divided
by eight. At zero regularization this is the original pair generator
away from particle coincidences.
-/

noncomputable section
open Finset Real Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation
open Rotation

variable {N : ℕ} {i j : Fin N} {s : ℝ} {φ : Configuration N → ℝ}

def pairOperator (i j : Fin N) (s : ℝ) (φ : Configuration N → ℝ) (V : Configuration N) :=
  rate s (relative i j V) / 8 * ∑ k, angular (angular φ i j k) i j k V

theorem pairOperator_smooth (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ) (i j : Fin N) :
    ContDiff ℝ ∞ (pairOperator i j s φ) :=
  (((rate_smooth hs).comp (relative i j).contDiff).div_const _).mul
    (ContDiff.sum fun k _ => contDiff_angular (contDiff_angular hφ i j k) i j k)

theorem angular_slice (hij : i ≠ j) (hφ : ContDiff ℝ ∞ φ) (k : Fin 3)
    (V : Configuration N) (r : Velocity) :
    X k (slice i j φ V) r = (2:ℝ)⁻¹ * angular φ i j k (replacePair i j V r) := by
  let W := replacePair i j V r
  have hd := hφ.differentiable (by simp) W
  have hf : KacAngular.field i j k W = (2:ℝ) • rot k r := by
    rw [KacAngular.field_apply,twice_relative i j W,map_smul,
      show relative i j W = r from relative_replacePair hij V r]
    rfl
  have he : KacAngular.direction i j k W = (2:ℝ) • spread i j (rot k r) := by
    change spread i j (KacAngular.field i j k W) = _
    rw [hf,map_smul]
  have hx := hd.hasFDerivAt.comp r (f := replacePair i j V) (replacePair_derivative i j V r)
  change fderiv ℝ (φ ∘ replacePair i j V) r (rot k r) = _ * angular φ i j k W
  rw [hx.fderiv,ContinuousLinearMap.comp_apply,angular_eq_fderiv hd,he,map_smul,smul_eq_mul]
  ring

theorem lap_slice (hij : i ≠ j) (hφ : ContDiff ℝ ∞ φ) (V : Configuration N) (r : Velocity) :
    lap (slice i j φ V) r = (4:ℝ)⁻¹ *
      ∑ k, angular (angular φ i j k) i j k (replacePair i j V r) := by
  rw [lap,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hu := contDiff_angular hφ i j k
  have he : X k (slice i j φ V) = fun z => (2:ℝ)⁻¹ * slice i j (angular φ i j k) V z :=
    funext (angular_slice hij hφ k V)
  rw [he,X_mul k contDiff_const (slice_regular hu i j V),Solid.X_scalar,
    angular_slice hij hu]
  ring

theorem pairOperator_slice (hij : i ≠ j) (hφ : ContDiff ℝ ∞ φ) (s : ℝ)
    (V : Configuration N) (r : Velocity) :
    pairOperator i j s φ (replacePair i j V r) =
      rate s r / 2 * lap (slice i j φ V) r := by
  rw [pairOperator,relative_replacePair hij,lap_slice hij hφ]
  ring

theorem pairOperator_zero (hφ : ContDiff ℝ ∞ φ) {V : Configuration N} (hv : V i ≠ V j) :
    pairOperator i j 0 φ V =
      particleDivergence (kacPairFlux φ i j) i V - particleDivergence (kacPairFlux φ i j) j V := by
  rw [KacAngular.pair hφ hv,pairOperator,rate,core_zero,twice_relative i j V,
    norm_smul,Real.norm_of_nonneg zero_le_two,mul_inv,mul_pow]
  ring

theorem pairOperator_limit (hφ : ContDiff ℝ ∞ φ) {V : Configuration N} (hv : V i ≠ V j) :
    Tendsto (fun s => pairOperator i j s φ V) (𝓝[>] 0)
      (𝓝 (particleDivergence (kacPairFlux φ i j) i V -
        particleDivergence (kacPairFlux φ i j) j V)) := by
  rw [← pairOperator_zero hφ hv,pairOperator,rate,core_zero]
  exact ((rate_tendsto (relative i j V)).div_const 8).mul_const _

theorem pairOperator_le (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ) {V : Configuration N}
    (hv : V i ≠ V j) : |pairOperator i j s φ V| ≤
      |particleDivergence (kacPairFlux φ i j) i V - particleDivergence (kacPairFlux φ i j) j V| := by
  rw [← pairOperator_zero hφ hv,pairOperator,pairOperator,abs_mul,abs_mul,
    abs_of_nonneg (div_nonneg (rate_nonneg hs _) (by norm_num : (0:ℝ) ≤ 8)),
    show rate 0 (relative i j V) = _ from core_zero _,abs_of_nonneg (by positivity : 0 ≤ (‖relative i j V‖^3)⁻¹ / 8)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate_le hs _) (by norm_num))
    (abs_nonneg _)

end FengWangKac.KacFisherPropagation
