import FengWangKac.FluxTruncation
import FengWangKac.WeakLocalizationGenerator
import FengWangKac.FluxMean
import FengWangKac.Exchangeable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The mean-field defect of Lemma 3.4

The pair defect is written in terms of the antisymmetric collision flux
of Definition 4.1. For smooth positive one-particle densities it agrees,
off the collision diagonal, with the quotient of the pair generator on
the tensor product by that product.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {i j : Fin N} {f : Velocity → ℝ} {V : Configuration N}

/-- One of the two divergence terms in the pair interaction. -/
def directedDefect (f : Velocity → ℝ) (v w : Velocity) :=
  velocityDivergence (fun x => collisionFlux f x w) v +
    ⟪collisionFlux f v w, logGradient f v⟫_ℝ

def pairDefect (f : Velocity → ℝ) (v w : Velocity) :=
  directedDefect f v w + directedDefect f w v

def meanFieldDefect (f : Velocity → ℝ) (V : Configuration N) :=
  (∑ i, ∑ j ∈ Ioi i, pairDefect f (V i) (V j)) / (N : ℝ) ^ 2 -
    (∑ i, meanDefect f (V i)) / N

def integratedDefect (f : Velocity → ℝ) (F : Configuration N → ℝ) :=
  ∫ V, meanFieldDefect f V * F V

theorem pairDefect_eq (f : Velocity → ℝ) (v w : Velocity) :
    pairDefect f v w =
      velocityDivergence (fun x => collisionFlux f x w) v +
      velocityDivergence (fun y => collisionFlux f y v) w +
      ⟪collisionFlux f v w, logGradient f v - logGradient f w⟫_ℝ := by
  unfold pairDefect directedDefect
  rw [inner_sub_right, collisionFlux_swap f v w, inner_neg_left]
  ring

theorem tensorDensity_update (f : Velocity → ℝ) (V : Configuration N) (i : Fin N)
    (v : Velocity) :
    tensorDensity f (Function.update V i v) = f v * ∏ k ∈ univ.erase i, f (V k) := by
  unfold tensorDensity
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem gradient_mul_const {g : Velocity → ℝ} {v : Velocity}
    (hg : DifferentiableAt ℝ g v) (a : ℝ) :
    gradient (fun x => g x * a) v = a • gradient g v := by
  simp only [gradient, fderiv_mul_const hg, map_smulₛₗ, starRingEnd_apply, star_trivial]

theorem gradient_eq_density_smul_logGradient (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (v : Velocity) : gradient f v = f v • logGradient f v := by
  unfold logGradient logDensity gradient
  rw [fderiv.log (hd v) (hp v).ne', map_smulₛₗ]
  simp [(hp v).ne']

theorem particleGradient_tensorDensity (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (V : Configuration N) (i : Fin N) :
    particleGradient (tensorDensity f) i V = tensorDensity f V • logGradient f (V i) := by
  simp only [particleGradient, tensorDensity_update]
  rw [gradient_mul_const (hd _), gradient_eq_density_smul_logGradient hd hp,
    smul_smul, mul_comm]
  congr 1
  exact mul_prod_erase univ (fun k : Fin N => f (V k)) (mem_univ i)

theorem kacPairFlux_tensorDensity (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (i j : Fin N) (V : Configuration N) :
    kacPairFlux (tensorDensity f) i j V = tensorDensity f V • collisionFlux f (V i) (V j) := by
  rw [kacPairFlux, particleGradient_tensorDensity hd hp, particleGradient_tensorDensity hd hp,
    ← smul_sub]
  simp only [collisionFlux, coulomb, real_inner_smul_right, div_eq_mul_inv]
  module

variable {G H : ℝ}

theorem directedDefect_tensor (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hne : V i ≠ V j) :
    particleDivergence (kacPairFlux (tensorDensity f) i j) i V =
      tensorDensity f V * directedDefect f (V i) (V j) := by
  have hij : i ≠ j := fun he => hne (congrArg V he)
  have ht : DifferentiableAt ℝ (tensorDensity (N := N) f) V := by
    unfold tensorDensity
    fun_prop
  have hh : kacPairFlux (tensorDensity f) i j =
      fun W => tensorDensity f W • collisionFlux f (W i) (W j) :=
    funext (kacPairFlux_tensorDensity hd hp i j)
  have hpair : DifferentiableAt ℝ (fun W : Configuration N => collisionFlux f (W i) (W j)) V :=
    (h.differentiableAt_pair hne).comp V (f := fun W : Configuration N => (W i, W j))
      (by fun_prop)
  rw [hh, particleDivergence_smul ht hpair,
    particleGradient_tensorDensity hd hp, real_inner_smul_left, real_inner_comm,
    directedDefect, mul_add]
  simp only [particleDivergence, particleGradient, Function.update_self,
    Function.update_of_ne hij.symm, velocityDivergence]

theorem pairGenerator_tensor (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hne : V i ≠ V j) :
    pairGenerator (tensorDensity f) V i j = tensorDensity f V * pairDefect f (V i) (V j) := by
  have hswap := directedDefect_tensor h hd hp hne.symm
  rw [kacPairFlux_swap] at hswap
  have hneg (X : Configuration N → Velocity) :
      particleDivergence (-X) j V = -particleDivergence X j V := by
    simp [particleDivergence, particleGradient, gradient, sum_neg_distrib]
  rw [hneg] at hswap
  rw [pairGenerator, directedDefect_tensor h hd hp hne, sub_eq_add_neg, hswap,
    pairDefect, mul_add]

/-- Identification of the defect with the generator divided by the
product law, including the two factors of the particle count. -/
theorem meanFieldDefect_eq_generator (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) :
    ∀ᵐ V : Configuration N ∂volume,
      meanFieldDefect f V = (kacGenerator (tensorDensity f) V / tensorDensity f V -
        ∑ i, meanDefect f (V i)) / N := by
  have hfree : ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i < j → V i ≠ V j := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_velocities_ne hij.ne
  filter_upwards [hfree] with V hV
  have heq : kacGenerator (tensorDensity f) V =
      tensorDensity f V * ((∑ i, ∑ j ∈ Ioi i, pairDefect f (V i) (V j)) / N) := by
    rw [kacGenerator, ← mul_div_assoc, mul_sum]
    refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun j hj => pairGenerator_tensor h hd hp (hV i j (mem_Ioi.mp hj))
  rw [heq, mul_div_cancel_left₀ _ (tensorDensity_pos hp V).ne', sub_div, div_div, ← sq,
    meanFieldDefect]

end FengWangKac
