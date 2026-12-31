import FengWangKac.BoltzmannHSLhPrice

/-! # Regularized inverse powers and coordinate fields for Hardy's inequality -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


def radius (r : ℝ) (v : Velocity) := r^2 + ‖v‖^2

def inverse (p r : ℝ) (v : Velocity) := radius r v ^ (-p)

def projection (i : Fin 3) (v : Velocity) := ⟪basis i,v⟫_ℝ

def current (i : Fin 3) (p r : ℝ) (v : Velocity) := projection i v * inverse p r v

theorem radius_pos (hr : 0 < r) (v : Velocity) : 0 < radius r v := by
  unfold radius
  positivity

theorem inverse_pos (hr : 0 < r) (p : ℝ) (v : Velocity) : 0 < inverse p r v :=
  Real.rpow_pos_of_pos (radius_pos hr v) _

theorem inverse_le (hr : 0 < r) (hp : 0 < p) (v : Velocity) :
    inverse p r v ≤ (r^2)^(-p) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    (neg_nonpos.mpr hp.le)

theorem projection_le (i : Fin 3) (v : Velocity) : |projection i v| ≤ ‖v‖ :=
  (abs_real_inner_le_norm (basis i) v).trans_eq (by rw [norm_basis,one_mul])

theorem projection_eq (i : Fin 3) (v : Velocity) :
    ⟪v,basis i⟫_ℝ = projection i v := real_inner_comm _ _

theorem projection_self (i : Fin 3) : projection i (basis i) = 1 := by
  rw [projection,real_inner_self_eq_norm_sq,norm_basis,one_pow]

theorem projection_sum (v : Velocity) : ∑ i : Fin 3, projection i v ^ 2 = ‖v‖^2 := by
  rw [Fin.sum_univ_three,← projection_eq,← projection_eq,← projection_eq]
  exact columns_sq 1 v

theorem projection_sq (i : Fin 3) (v : Velocity) (r : ℝ) :
    projection i v ^ 2 ≤ radius r v := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (projection_le i v) 2
  rw [sq_abs] at hh
  exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem current_le (hp : 1 < p) (hr : 0 < r) (i : Fin 3) (v : Velocity) :
    |current i p r v| ≤ 1+(r^2)^(-p) := by
  rw [current,abs_mul,abs_of_pos (inverse_pos hr p v)]
  refine (mul_le_mul_of_nonneg_right (projection_le _ _) (inverse_pos hr p v).le).trans ?_
  rcases le_total ‖v‖ 1 with hv|hv
  · exact (mul_le_of_le_one_left (inverse_pos hr p v).le hv).trans
      ((inverse_le hr (by linarith : 0 < p) v).trans (le_add_of_nonneg_left zero_le_one))
  have hh : ‖v‖ ≤ radius r v := by unfold radius; nlinarith [sq_nonneg r]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [inverse,Real.rpow_neg (radius_pos hr v).le,← div_eq_mul_inv,
    div_le_one (by exact Real.rpow_pos_of_pos (radius_pos hr v) _)]
  exact hh.trans ((Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (hv.trans hh) hp.le))

theorem inverse_deriv (hr : 0 < r) (p : ℝ) (v : Velocity) :
    HasFDerivAt (inverse p r)
      ((-2*p*inverse p r v/radius r v) • innerSL ℝ v) v := by
  have hd : HasFDerivAt (radius r) ((2:ℝ) • innerSL ℝ v) v :=
    (Packets.norm_squared_deriv v).const_add _
  have he := (Real.hasDerivAt_rpow_const (p := -p) (x := radius r v)
    (.inl (radius_pos hr v).ne')).comp_hasFDerivAt v hd
  rw [Real.rpow_sub (radius_pos hr v),Real.rpow_one,smul_smul] at he
  unfold inverse
  exact he.congr_fderiv (by congr 1; ring)

theorem current_deriv (hr : 0 < r) (i : Fin 3) (p : ℝ) (v : Velocity) :
    HasFDerivAt (current i p r)
      (projection i v • ((-2*p*inverse p r v/radius r v) • innerSL ℝ v) +
        inverse p r v • innerSL ℝ (basis i)) v :=
  (show HasFDerivAt (projection i) (innerSL ℝ (basis i)) v from
    (innerSL ℝ (basis i)).hasFDerivAt).mul (inverse_deriv hr p v)

theorem current_diff (hr : 0 < r) (i : Fin 3) (p : ℝ) :
    Differentiable ℝ (current i p r) := fun _ => (current_deriv hr i p _).differentiableAt

theorem current_formula (hr : 0 < r) (i : Fin 3) (p : ℝ) (v x : Velocity) :
    fderiv ℝ (current i p r) v x = inverse p r v * projection i x -
      2*p*inverse p r v * (projection i v * ⟪v,x⟫_ℝ / radius r v) := by
  rw [(current_deriv hr i p v).fderiv]
  simp [projection]
  ring

theorem current_norm (hr : 0 < r) (hp : 0 < p) (i : Fin 3) (v : Velocity) :
    ‖fderiv ℝ (current i p r) v‖ ≤ (1+2*p) * (r^2)^(-p) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := radius_pos hr v
  have hh := inverse_pos hr p v
  have he : |projection i v * ⟪v,x⟫_ℝ / radius r v| ≤ ‖x‖ := by
    rw [abs_div,abs_mul,abs_of_pos h,div_le_iff₀ h]
    refine (mul_le_mul (projection_le _ _) (abs_real_inner_le_norm v x)
      (abs_nonneg _) (norm_nonneg _)).trans ?_
    unfold radius
    linarith only [mul_nonneg (sq_nonneg r) (norm_nonneg x)]
  rw [current_formula hr,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (by positivity : 0 < 2*p*inverse p r v)]
  have hu := inverse_le hr hp v
  exact (add_le_add (mul_le_mul hu (projection_le i x) (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) he (abs_nonneg _)
      (by positivity))).trans_eq (by ring)

def probe (i : Fin 3) (p r : ℝ) (x : Velocity) (v : Velocity) := current i p r (v-x)

theorem probe_deriv (hr : 0 < r) (i : Fin 3) (p : ℝ) (x v : Velocity) :
    HasFDerivAt (probe i p r x) (fderiv ℝ (current i p r) (v-x)) v :=
  (current_diff hr i p _).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const x)

theorem probe_field (hr : 0 < r) (hp : 1 < p) (i : Fin 3) (x : Velocity) :
    Field (probe i p r x) (1 + (1+2*p)*(r^2)^(-p)) := by
  have h : 0 < p := by linarith
  refine ⟨by positivity,(show Differentiable ℝ (probe i p r x) from
    fun v => (probe_deriv hr i p x v).differentiableAt).continuous,?_,?_⟩
  · intro v
    refine (current_le hp hr i _).trans ((add_le_add le_rfl
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+2*p))).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bracket_ge_one _))
  intro v z _
  rw [probe,probe,← Real.norm_eq_abs]
  refine ((convex_univ : Convex ℝ (univ : Set Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => current_diff hr i p y) (fun y _ => current_norm hr h i y)
    (mem_univ (v-x)) (mem_univ (v+z-x))).trans ?_
  rw [show v+z-x-(v-x) = z by abel]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bracket_ge_one _)))) (norm_nonneg _)

end Fisher.Clipped
end FengWangKac.Boltzmann
