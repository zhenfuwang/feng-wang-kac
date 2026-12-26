import FengWangKac.HigherContraction

/-!
# Right inverse for a nondegenerate diffusion frame

The covariance operator is positive definite. Solving with this
operator and projecting back onto the original frame yields a row
of coefficients with squared norm at most the reciprocal ellipticity
constant times the squared norm of the prescribed row.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace

namespace FengWangKac.InitialCoupling
open Higher

def covariance (S : DiffusionFrame) : Velocity →ₗ[ℝ] Velocity where
  toFun p := ∑ k, ⟪p, S k⟫_ℝ • S k
  map_add' p q := by simp only [inner_add_left,add_smul,sum_add_distrib]
  map_smul' c p := by simp only [real_inner_smul_left,smul_sum,smul_smul,RingHom.id_apply]

theorem covariance_pair (S : DiffusionFrame) (p q : Velocity) :
    ⟪q, covariance S p⟫_ℝ = frameBilinear S p q := by
  change ⟪q,∑ k, ⟪p,S k⟫_ℝ • S k⟫_ℝ = _
  simp only [inner_sum,real_inner_smul_right,frameBilinear]

variable {S : DiffusionFrame} {c : ℝ}

theorem covariance_injective (hc : 0 < c) (hS : ∀ p, c * ‖p‖^2 ≤ frameQuadratic S p) :
    Function.Injective (covariance S) := by
  refine (injective_iff_map_eq_zero (covariance S)).mpr fun p hp => ?_
  have he := covariance_pair S p p
  rw [hp,inner_zero_right,frameBilinear_self] at he
  by_contra h
  exact (not_lt_of_ge ((hS p).trans_eq he.symm)) (mul_pos hc (pow_pos (norm_pos_iff.mpr h) 2))

theorem solve_row (hc : 0 < c) (hS : ∀ p, c * ‖p‖^2 ≤ frameQuadratic S p)
    (v : Velocity) : ∃ p, covariance S p = v ∧ frameQuadratic S p ≤ ‖v‖ ^ 2 / c := by
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective (covariance_injective hc hS) v
  have he := covariance_pair S p p
  rw [hp,frameBilinear_self] at he
  have hu := he.symm.trans_le (real_inner_le_norm _ _)
  have hn : c * ‖p‖ ≤ ‖v‖ := by
    by_cases hz : p = 0
    · simp [hz]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    rw [mul_assoc,← sq,mul_comm ‖v‖]
    exact (hS p).trans hu
  refine ⟨p,hp,hu.trans ((le_div_iff₀ hc).mpr ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right hn (norm_nonneg v)]

theorem basis_inner (i : Fin 3) (v : Velocity) : ⟪basis i,v⟫_ℝ = v i := by
  simp [basis,EuclideanSpace.inner_single_left]

theorem lift_rows (hc : 0 < c) (hS : ∀ p, c * ‖p‖ ^ 2 ≤ frameQuadratic S p)
    (V : Fin 3 → Velocity) :
    ∃ b : DiffusionFrame, (∀ i j, ∑ k, b k i * S k j = V i j) ∧
      frameTrace b ≤ ∑ i, ‖V i‖ ^ 2 / c := by
  choose P hP hq using fun i => solve_row hc hS (V i)
  let b : DiffusionFrame := fun k => WithLp.toLp 2 (fun i => ⟪P i,S k⟫_ℝ)
  refine ⟨b,fun i j => ?_,?_⟩
  · have he := covariance_pair S (P i) (basis j)
    rw [hP,basis_inner,frameBilinear] at he
    simp_rw [basis_inner] at he
    exact he.symm
  · unfold frameTrace
    conv_lhs => simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    rw [sum_comm]
    exact sum_le_sum fun i _ => hq i

end FengWangKac.InitialCoupling
