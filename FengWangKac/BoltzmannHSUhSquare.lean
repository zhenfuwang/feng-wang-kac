import FengWangKac.BoltzmannHSUhTransfer
import FengWangKac.BoltzmannHessianLinear

/-! # Completing the score square in the two-particle Hessian test -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

theorem pairBend_diag (hf : Weight f c C a A) (q : Pair) (ξ : Velocity) :
    pairBend f q.1 q.2 ξ ξ ξ ξ = pairSlope f q.1 q.2 ξ ξ ^ 2 -
      (curvature f q.1 ξ ξ + curvature f q.2 ξ ξ) := by
  simp only [pairBend,pairSlope,hf.bend_eq,curvature,← hf.score,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Only the difference between the prescribed score and the total score
appears in addition to the sum of the two curvatures. -/
theorem center_square (hf : Weight f c C a A) (p : ℝ) (E : Axes) (h : coeff)
    (ℓ : Covector) (q : Pair) :
    centerEval p E h ℓ f q =
      value p E h (curvature f q.1 + curvature f q.2) -
        ∑ i, p*h i^(p-1)*(ℓ (E i) - pairSlope f q.1 q.2 (E i) (E i))^2 := by
  unfold centerEval value
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairBend_diag hf q,term,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  ring

theorem center_diagonal (hf : Datum f C a L) (hv : linearEnergy v ≤ pairSize q)
    (hE : Orthonormal ℝ E) (i : Fin 3) :
    |Appendix.Regularized.slope f v (E i)| ≤ (L+1)*pairSize q ∧
      ‖curvature f v‖ ≤ (L+1)*pairSize q := by
  have hw : Weight f (f 0 * exp (-L)) C a (L+1) := ⟨hf.slice.bounds,hf.smooth⟩
  have hL := hf.nonneg
  have ht := bracket_ge_one v
  have hs : bracket v ^ 2 ≤ pairSize q := (bracket_sq v).le.trans hv
  rw [hw.score]
  constructor
  · refine (eval_bound _ _).trans ?_
    rw [hE.norm_eq_one i,mul_one]
    exact (hf.first v).trans (mul_le_mul (by linarith)
      ((show bracket v ≤ bracket v^2 by nlinarith).trans hs)
      (zero_le_one.trans ht) (by positivity))
  refine (norm_neg (fderiv ℝ (fderiv ℝ (logDensity f)) v)).le.trans ?_
  exact (hf.second v).trans (mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity))

theorem center_diagonal_pair (hf : Datum f C a L) (q : Pair)
    (hE : Orthonormal ℝ E) (i : Fin 3) :
    let K := (L+1)*pairSize q
    |pairSlope f q.1 q.2 (E i) (E i)| ≤ 6*K^2 ∧
    |pairBend f q.1 q.2 (E i) (E i) (E i) (E i)| ≤ 6*K^2 := by
  have hw : Weight f (f 0 * exp (-L)) C a (L+1) := ⟨hf.slice.bounds,hf.smooth⟩
  have hL := hf.nonneg
  let K := (L+1)*pairSize q
  have hK : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (by linarith) (pairSize_one q)
  have hi : K ≤ K^2 := by nlinarith
  have hu := center_diagonal hf (pairSize_left q) hE i
  have hv := center_diagonal hf (pairSize_right q) hE i
  have hs : |pairSlope f q.1 q.2 (E i) (E i)| ≤ 2*K := by
    rw [pairSlope,two_mul]
    exact (abs_add_le _ _).trans (add_le_add hu.1 hv.1)
  refine ⟨hs.trans (by change 2*K ≤ 6*K^2; linarith),?_⟩
  rw [pairBend_diag hw q]
  refine (abs_sub _ _).trans ?_
  rw [abs_pow]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    ((abs_add_le _ _).trans (add_le_add ((diag_le hE _ i).trans hu.2)
      ((diag_le hE _ i).trans hv.2)))).trans ?_
  change (2*K)^2 + (K+K) ≤ 6*K^2
  linarith

theorem centerEval_bound (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hm : Maximizer p (curvature f v) E h) (hv : linearEnergy v ≤ pairSize q) :
    |centerEval p E h (Appendix.Regularized.slope f v) f q| ≤
      162*(L+1)^5*pairSize q^5 := by
  let K := (L+1)*pairSize q
  have hL := hf.nonneg
  have hK : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (by linarith) (pairSize_one q)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _i : Fin 3, 9*K^3*(6*K^2)) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hy,hz⟩ := center_diagonal_pair hf q hm.ortho i
    obtain ⟨hx,hw⟩ := center_diagonal hf hv hm.ortho i
    have hu : |(1:ℝ)| ≤ 6*K^2 := by rw [abs_one]; nlinarith
    simpa only [mul_one] using simple_price hp hp' hK
      ⟨hm.nonneg i,(hm.le_norm i).trans hw⟩ hx (by positivity) hy hu hz
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,K]
  push_cast
  exact le_of_eq (by ring)

theorem centerEvent_bound (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hm : ∀ v, Maximizer p (curvature f v) (e v) (k v)) (x : Event) :
    |centerEvent p e k f x| ≤ (324*C^2*(L+1)^5) *
      (pairBell a x.1 * pairSize x.1 ^ 5) := by
  have h₁ : linearEnergy x.1.1 ≤ pairSize (after x) := by
    rw [after,pairSize_outgoing]; exact pairSize_left _
  have h₂ := centerEval_bound hp hp' hf (hm x.1.1) h₁
  rw [show pairSize (after x) = pairSize x.1 from pairSize_outgoing _ _] at h₂
  have h₃ := centerEval_bound hp hp' hf (hm x.1.1) (pairSize_left x.1)
  have h₄ : 0 ≤ C^2 * pairBell a x.1 := mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (product_pos hf.density _),
    abs_of_pos (product_pos hf.density _)]
  exact (add_le_add (mul_le_mul (hf.slice.bounds.outgoing_upper x) h₂ (abs_nonneg _) h₄)
    (mul_le_mul (hf.slice.bounds.pair_upper x.1) h₃ (abs_nonneg _) h₄)).trans_eq (by unfold before; ring)

end Fisher.Hessian
end FengWangKac.Boltzmann
