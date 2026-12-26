import FengWangKac.ReferenceEvolution
import FengWangKac.Dissipation

/-!
# Logarithmic chain rule for the master generator

The carré du champ of the logarithmic product is the collision form of
the one-particle scores. This identifies the test function and quadratic
term in the weak entropy calculation of Lemma 3.4.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {V : Configuration N} {i j : Fin N}

def logTensor (f : Velocity → ℝ) (V : Configuration N) := log (tensorDensity f V)

def productScore (f : Velocity → ℝ) (V : Configuration N) : Configuration N :=
  fun i => logGradient f (V i)

theorem particleGradient_logTensor (hp : ∀ v, 0 < f v)
    (V : Configuration N) (i : Fin N) :
    particleGradient (logTensor f) i V = logGradient f (V i) := by
  have heq (v : Velocity) :
      logTensor f (Function.update V i v) =
        logDensity f v + log (∏ k ∈ univ.erase i, f (V k)) := by
    rw [logTensor, tensorDensity_update, log_mul (hp v).ne'
      (prod_pos (fun k _ => hp (V k))).ne']
    rfl
  simp only [particleGradient, heq, logGradient, gradient, fderiv_add_const]

theorem kacPairFlux_logTensor (hp : ∀ v, 0 < f v) (i j : Fin N) :
    kacPairFlux (logTensor f) i j = fun V => collisionFlux f (V i) (V j) := by
  funext V
  rw [kacPairFlux, particleGradient_logTensor hp, particleGradient_logTensor hp]
  rfl

theorem pairGenerator_logTensor (hp : ∀ v, 0 < f v)
    (hij : i ≠ j) (V : Configuration N) :
    pairGenerator (logTensor f) V i j + pairCost V (productScore f V) i j =
      pairDefect f (V i) (V j) := by
  have hswap : particleDivergence (kacPairFlux (logTensor f) i j) j V =
      -particleDivergence (kacPairFlux (logTensor f) j i) j V := by
    rw [kacPairFlux_swap]
    simp [particleDivergence, particleGradient, gradient, sum_neg_distrib]
  have hcost : pairCost V (productScore f V) i j =
      ⟪collisionFlux f (V i) (V j), logGradient f (V i) - logGradient f (V j)⟫_ℝ :=
    real_inner_comm _ _
  rw [pairGenerator, hswap, sub_neg_eq_add, hcost, pairDefect_eq,
    kacPairFlux_logTensor hp, kacPairFlux_logTensor hp]
  simp only [particleDivergence, particleGradient, Function.update_self,
    Function.update_of_ne hij, Function.update_of_ne hij.symm, velocityDivergence]

theorem meanFieldDefect_logTensor (hp : ∀ v, 0 < f v)
    (V : Configuration N) :
    meanFieldDefect f V =
      (kacGenerator (logTensor f) V + collisionForm V (productScore f V) -
        ∑ i, meanDefect f (V i)) / N := by
  have hpair : (∑ i, ∑ j ∈ Ioi i, pairDefect f (V i) (V j)) =
      ∑ i, ∑ j ∈ Ioi i,
        (pairGenerator (logTensor f) V i j + pairCost V (productScore f V) i j) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ hj =>
      (pairGenerator_logTensor hp (mem_Ioi.mp hj).ne V).symm
  rw [meanFieldDefect, hpair, kacGenerator, collisionForm, sub_div, ← add_div, div_div, ← sq]
  simp only [filter_lt_eq_Ioi, sum_add_distrib, pairGenerator]

theorem LandauFluxEquationAt.defect_logTensor {u : ℝ → Velocity → ℝ} {t : ℝ}
    (he : LandauFluxEquationAt u t) (ht : 0 < t) (hd : Differentiable ℝ (u t))
    (hp : ∀ r, 0 ≤ r → ∀ v, 0 < u r v) (hJ : Differentiable ℝ (meanFlux (u t)))
    (V : Configuration N) :
    meanFieldDefect (u t) V =
      (kacGenerator (logTensor (u t)) V + collisionForm V (productScore (u t) V) -
        deriv (fun r => logTensor (u r) V) t) / N := by
  have htime : deriv (fun r => logTensor (u r) V) t = ∑ i, meanDefect (u t) (V i) :=
    (he.log_tensor ht hd hp hJ V).deriv
  rw [htime, meanFieldDefect_logTensor (hp t ht.le)]

end FengWangKac
