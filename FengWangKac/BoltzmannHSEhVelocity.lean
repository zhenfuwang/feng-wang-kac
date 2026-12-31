import FengWangKac.BoltzmannAppendixJetTime
import FengWangKac.BoltzmannContinuationTest

/-! # A common integrable majorant for the physical cutoff velocity and its first two derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Hessian
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized

variable {a s K L R T Λ γ : ℝ} {g : Velocity → ℝ} {b : Angular}
variable {u : ℝ → Velocity → ℝ}

private def jetPrice (K L : ℝ) :=
  K + 3*(K + K*L) + 3*(3*(K + K*L + (K*L + K*L*L)))

private theorem dressed_jet_bound (hm : MaxwellBounds a Λ) (hg : Guard 2 g K L R) (v : Velocity) :
    |dressed a g v| + ‖fderiv ℝ (dressed a g) v‖ + ‖fderiv ℝ (fderiv ℝ (dressed a g)) v‖ ≤
      bell (Λ * jetPrice K L) (1/(8*a)) v := by
  have hf := hm.base.smooth.differentiable (by norm_num)
  have hp : 0 ≤ Λ * veil a v := mul_nonneg hm.base.pos.le (veil_pos _ _).le
  have hb := hm.base.bound v
  have h₁ (i : Fin 3) : |D (basis i) (thermal a 0) v| ≤ Λ * veil a v :=
    (hm [i] (by simp)).bound v
  have h₂ (i j : Fin 3) : |D (basis i) (D (basis j) (thermal a 0)) v| ≤ Λ * veil a v :=
    (hm [i,j] (by simp)).bound v
  have hd (i : Fin 3) : Differentiable ℝ (D (basis i) (thermal a 0)) :=
    (hm [i] (by simp)).smooth.differentiable (by norm_num)
  have h₀ : |dressed a g v| ≤ Λ * veil a v * K := by
    rw [dressed,abs_mul]
    exact mul_le_mul hb (hg.cap.sup.bound v) (abs_nonneg _) hp
  have hd₁ : ‖fderiv ℝ (dressed a g) v‖ ≤ 3*(Λ * veil a v * K + Λ * veil a v * (K*L)) := by
    apply first_basis_bound
    intro i
    unfold dressed
    rw [D_mul hf hg.diff]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (h₁ i) (hg.cap.sup.bound v) (abs_nonneg _) hp
    · rw [abs_mul]
      exact mul_le_mul hb ((hg.direction i).cap.sup.bound v) (abs_nonneg _) hp
  have hd₂ : ‖fderiv ℝ (fderiv ℝ (dressed a g)) v‖ ≤
      3*(3*(Λ * veil a v * K + Λ * veil a v * (K*L) +
           (Λ * veil a v * (K*L) + Λ * veil a v * (K*L*L)))) := by
    have hs : ContDiff ℝ 2 g := by simpa using hg.smooth
    refine second_basis_bound (hm.base.smooth.mul hs) ?_
    intro i j
    have he : D (basis j) (dressed a g) = fun x =>
        D (basis j) (thermal a 0) x * g x + thermal a 0 x * D (basis j) g x :=
      funext (D_mul hf hg.diff (basis j))
    have hfi : Differentiable ℝ (fun x => D (basis j) (thermal a 0) x * g x) :=
      (hd j).mul hg.diff
    have hgj : Differentiable ℝ (fun x => thermal a 0 x * D (basis j) g x) :=
      hf.mul (hg.direction j).diff
    rw [he,D_add hfi hgj,
      D_mul (hd j) hg.diff,D_mul hf (hg.direction j).diff]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]
      exact mul_le_mul (h₂ i j) (hg.cap.sup.bound v) (abs_nonneg _) hp
    · rw [abs_mul]
      exact mul_le_mul (h₁ j) ((hg.direction i).cap.sup.bound v) (abs_nonneg _) hp
    · rw [abs_mul]
      exact mul_le_mul (h₁ i) ((hg.direction j).cap.sup.bound v) (abs_nonneg _) hp
    · rw [abs_mul]
      exact mul_le_mul hb (((hg.direction j).direction i).cap.sup.bound v) (abs_nonneg _) hp
  refine (add_le_add (add_le_add h₀ hd₁) hd₂).trans_eq ?_
  unfold bell veil jetPrice
  ring

theorem velocity_bound (h : Orbit b γ u T s) :
    ∃ M : Velocity → ℝ, Integrable (fun v => bracket v ^ 6 * M v) ∧
      (∀ v, 0 ≤ M v) ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ v,
        |Q (full b γ) (u t) (u t) v| + ‖fderiv ℝ (Q (full b γ) (u t) (u t)) v‖ +
        ‖fderiv ℝ (fderiv ℝ (Q (full b γ) (u t) (u t))) v‖ ≤ M v := by
  letI := h.cutoff.angleFinite
  obtain ⟨K,L,R,hg⟩ := h.control
  obtain ⟨Λ,hp⟩ := maxwell_bounds (width_pos h.parameter)
  let J := price (angleMeasure b) γ (width s) Λ * K * K
  have hs := width_pos h.parameter
  have hJ : 0 ≤ J := (hg.velocity h.soft hp (left_mem_Icc.mpr h.time)).cap.nonneg
  have hL : 0 ≤ L := zero_le_one.trans hg.scale
  refine ⟨bell (Λ * jetPrice J L) (1/(8*width s)),
    Continuation.power_bell 3 (by positivity) _, ?_, ?_⟩
  · intro v
    exact mul_nonneg (mul_nonneg hp.base.pos.le (by unfold jetPrice; positivity)) (exp_pos _).le
  intro t ht v
  have he : Q (full b γ) (u t) (u t) = dressed (width s)
      (rhs (angleMeasure b) γ (width s) (normalized s u t) (normalized s u t)) := by
    funext y
    have hh := regularCollision_Q h.cutoff h.soft hp (hg.guard t ht).cap.sup y
    simp only [normalized,dressed_quotient h.parameter] at hh
    exact hh.symm
  rw [he]
  exact dressed_jet_bound hp (hg.velocity h.soft hp ht) v

end FengWangKac.Boltzmann.Fisher.Hessian
