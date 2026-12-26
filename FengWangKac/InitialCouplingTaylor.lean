import FengWangKac.InitialCouplingFrame
import FengWangKac.HigherGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quadratic Taylor errors for diffusion entries

Only the scalar entries require differentiability. Two applications
of the mean value theorem give a quadratic bound from the ordered
coordinate derivatives of the convolution coefficient.
-/

noncomputable section
open Real Finset Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialCoupling
open Higher Bernstein

variable {f : Velocity → ℝ} {C : ℝ}

theorem expand (L : Velocity →L[ℝ] ℝ) (v : Velocity) :
    L v = ∑ i, v i * L (basis i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i) : e i = basis i := EuclideanSpace.basisFun_apply _ _ _
  have h := congrArg L (e.sum_repr' v)
  simp only [map_sum,map_smul,smul_eq_mul,he,basis_inner] at h
  exact h.symm

theorem apply_le (L : Velocity →L[ℝ] ℝ) (hb : ∀ i, |L (basis i)| ≤ C) (v : Velocity) :
    |L v| ≤ 3 * C * ‖v‖ := by
  rw [expand L]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖v‖ * C := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (coord_le v i) (hb i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem mean (hd : Differentiable ℝ f) (x v : Velocity) :
    ∃ t ∈ Ioo (0:ℝ) 1, f (x + v) - f x = D v f (x + t • v) := by
  let g := fun t : ℝ => f (x + t • v)
  have hg (t : ℝ) : HasDerivAt g (D v f (x + t • v)) t := by
    have hl : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (hd (x+t • v)).hasFDerivAt.comp_hasDerivAt t hl
  have hdiff : Differentiable ℝ g := fun t => (hg t).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope g zero_lt_one hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [(hg t).deriv] at he
  exact ⟨t,ht,by simpa [g] using he.symm⟩

theorem taylor (hC : 0 < C) (hd : Differentiable ℝ f)
    (hd' : ∀ i, Differentiable ℝ (D (basis i) f))
    (hb : ∀ z i j, |D (basis i) (D (basis j) f) z| ≤ C) (x v : Velocity) :
    |f (x + v) - f x - D v f x| ≤ 9 * C * ‖v‖^2 := by
  obtain ⟨t,ht,he⟩ := mean hd x v
  have hv : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  let L := fderiv ℝ f (x + t • v) - fderiv ℝ f x
  have hL (j) : |L (basis j)| ≤ 3 * C * ‖v‖ := by
    obtain ⟨r,_,hr⟩ := mean (hd' j) x (t • v)
    change |D (basis j) f (x + t • v) - D (basis j) f x| ≤ _
    rw [hr]
    exact (apply_le _ (fun i => hb _ i j) _).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [he]
  exact (apply_le L hL v).trans_eq (by ring)

variable {A B G c : ℝ} {S : Velocity → DiffusionFrame}

theorem initial_entries (hb : HigherBounds A B G c f S) (x v : Velocity) (i j : Fin 3) :
    |D v (entries S i j) x| ≤ 3 * A * ‖v‖ ∧
    |entries S i j (x+v) - entries S i j x - D v (entries S i j) x| ≤ 9 * A * ‖v‖^2 := by
  refine ⟨apply_le _ (fun k => ?_) v,taylor hb.a_pos (hb.diff i j)
    (fun k => hb.diff' (basis k) i j) (fun z k m => ?_) x v⟩
  · exact (hb.first x k i j).trans (div_le_self hb.a_pos.le (one_le_pow₀ (bracket_ge_one _)))
  · exact (hb.second z k m i j).trans (div_le_self hb.a_pos.le (one_le_pow₀ (bracket_ge_one _)))

end FengWangKac.InitialCoupling
