import FengWangKac.InitialCouplingLinear

/-!
# Coupling a frame to a prescribed symmetric first variation

The same perturbation b works at both signs. Its linear cross terms
give the prescribed matrix, while its quadratic remainder is bounded
by the trace of b. The contraction estimate works for arbitrary linear
operators, with no symmetry assumption.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace

namespace FengWangKac.InitialCoupling
open Higher Bernstein

def entry (S : DiffusionFrame) (i j : Fin 3) := frameBilinear S (basis i) (basis j)

theorem entry_eq (S : DiffusionFrame) (i j : Fin 3) :
    entry S i j = ∑ k, S k i * S k j := by
  simp only [entry,frameBilinear,basis_inner]

theorem coord_le (v : Velocity) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa only [basis_inner,show ‖basis i‖ = 1 by simp [basis],one_mul] using
    abs_real_inner_le_norm (basis i) v

theorem entry_trace (S : DiffusionFrame) (i j : Fin 3) : |entry S i j| ≤ frameTrace S := by
  rw [entry_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,sq]
  exact mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _)

theorem perturbed (S b : DiffusionFrame) (e : ℝ) (i j : Fin 3) :
    entry (fun k => S k + e • b k) i j =
      entry S i j + e * ((∑ k, b k i * S k j) + ∑ k, b k j * S k i) +
        e ^ 2 * entry b i j := by
  simp only [entry_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    ← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem lift_symmetric {S : DiffusionFrame} {c a : ℝ} (hc : 0 < c)
    (hS : ∀ p, c * ‖p‖^2 ≤ frameQuadratic S p) (A : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, |A i j| ≤ a) :
    ∃ b : DiffusionFrame, frameTrace b ≤ 9 * (a/2)^2 / c ∧ ∀ e : ℝ, ∀ i j,
      entry (fun k => S k + e • b k) i j = entry S i j + e * A i j + e^2 * entry b i j := by
  let V : Fin 3 → Velocity := fun i => WithLp.toLp 2 (fun j => A i j / 2)
  have hv (i : Fin 3) : ‖V i‖^2 ≤ 3 * (a/2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, (a/2)^2 := by
        apply sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        change |A i j / 2| ^ 2 ≤ _
        rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (ha i j) zero_le_two) _
      _ = _ := by simp
  obtain ⟨b,hb,ht⟩ := lift_rows hc hS V
  refine ⟨b,ht.trans ?_,fun e i j => ?_⟩
  · refine (sum_le_sum (s := univ) fun i _ => div_le_div_of_nonneg_right (hv i) hc.le).trans_eq ?_
    simp
    ring
  · rw [perturbed,hb,hb]
    change _ + e * (A i j / 2 + A j i / 2) + _ = _
    rw [← hs i j,add_halves]

theorem hessian_expansion (S : DiffusionFrame) (H : Velocity →L[ℝ] Velocity) :
    frameHessian S H = ∑ i, ∑ j, ⟪H (basis i),basis j⟫_ℝ * entry S j i := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [frame_hessian_expand e]
  refine sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  simp only [e,EuclideanSpace.basisFun_apply,basis,entry]

theorem hessian_difference {S T : DiffusionFrame} {a : ℝ}
    (ha : ∀ i j, |entry S i j - entry T i j| ≤ a) (H : Velocity →L[ℝ] Velocity) :
    |frameHessian S H - frameHessian T H| ≤ 9 * (‖H‖ * a) := by
  rw [hessian_expansion,hessian_expansion]
  simp only [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖H‖ * a := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_mul ?_ (ha j i) (abs_nonneg _) (norm_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      simpa [basis] using H.le_opNorm (basis i)
    _ = _ := by simp; ring

end FengWangKac.InitialCoupling
