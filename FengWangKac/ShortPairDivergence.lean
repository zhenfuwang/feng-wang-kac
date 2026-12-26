import FengWangKac.ShortPairBasic
import FengWangKac.FluxTruncation
import FengWangKac.Exchangeable

/-!
# A Coulomb divergence bound from a two-point estimate

The derivative of the coefficient is accounted for by a difference
quotient of the entire flux. On the diagonal every coordinate derivative
in the divergence vanishes by orthogonality along the coordinate line.
-/

noncomputable section
open MeasureTheory Real Finset Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace FengWangKac.ShortPair

variable {N : ℕ}

def field (p : Velocity → Velocity) (w v : Velocity) :=
  coulomb (v-w) (p v - p w)

/-- Orthogonality gives the coordinate derivatives even when the vector
field fails to be differentiable at a coincidence. -/
theorem divergence_self (p : Velocity → Velocity) (w : Velocity) :
    velocityDivergence (field p w) w = 0 := by
  refine sum_eq_zero fun k _ => ?_
  let g (x : Velocity) := field p w x k
  let e : Velocity := EuclideanSpace.single k 1
  have hcoord : gradient g w k = fderiv ℝ g w e := by
    have h := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient g w)
    simpa only [gradient, toDual_symm_apply, star_trivial, one_mul] using h.symm
  rw [hcoord]
  by_cases hg : DifferentiableAt ℝ g w
  · have hz (t : ℝ) : g (w+t • e) = 0 := by
      by_cases ht : t = 0
      · simp [ht,g,field]
      have h : ⟪(w+t • e) - w,field p w (w+t • e)⟫_ℝ = 0 := coulomb_orthogonal _ _
      rw [add_sub_cancel_left,real_inner_smul_left] at h
      have h' := (mul_eq_zero.mp h).resolve_left ht
      rw [real_inner_comm] at h'
      simpa only [e,EuclideanSpace.inner_single_right,star_trivial,one_mul] using h'
    have hline : HasDerivAt (fun t : ℝ => w+t • e) e 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add w
    have hd : HasDerivAt (fun t : ℝ => g (w+t • e)) (fderiv ℝ g w e) 0 := by
      have h0 : HasFDerivAt g (fderiv ℝ g w) (w+(0:ℝ) • e) := by
        simpa using hg.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hline
    simp only [hz] at hd
    exact hd.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hg]
    rfl

private theorem divergence_le_lipschitz {X : Velocity → Velocity} {v : Velocity} {L : ℝ}
    (hl : 0 ≤ L) (hb : ∀ᶠ x in 𝓝 v, ‖X x - X v‖ ≤ L * ‖x-v‖) :
    |velocityDivergence X v| ≤ 3 * L := by
  have h (k : Fin 3) : |gradient (fun y => X y k) v k| ≤ L := by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ k).trans ?_
    rw [gradient, LinearIsometryEquiv.norm_map]
    apply norm_fderiv_le_of_lip' ℝ hl
    filter_upwards [hb] with x hx
    exact (PiLp.norm_apply_le (X x-X v) k).trans hx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun k _ => h k)).trans_eq ?_)
  simp

theorem divergence_le {p : Velocity → Velocity} {U : Velocity → ℝ} {v w : Velocity}
    (hne : v ≠ w) (hc : Continuous U) (hu : ∀ x, 0 < U x)
    (hp : ∀ x y, ‖v-w‖⁻¹ * ‖p x - p y‖ ≤ (U x + U y) * ‖x-y‖) :
    |velocityDivergence (field p w) v| ≤ 60 * (U v + U w) := by
  have hvw := norm_sub_pos_iff.mpr hne
  have hd (x y : Velocity) : ‖p x - p y‖ ≤
      (‖v-w‖ * (U x + U y)) * ‖x-y‖ :=
    (inv_mul_le_iff₀ hvw).mp (hp x y) |>.trans_eq (mul_assoc _ _ _).symm
  have hv := hu v
  have hw := hu w
  rw [show 60 * (U v + U w) = 3 * (20 * (U v + U w)) by ring]
  apply divergence_le_lipschitz (by positivity)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by linarith : U v < 2 * U v))] with x hx
  have hx' : U x < 2 * U v := hx
  have hu' := hu x
  have h₁ := coulomb_difference (q := p v - p w) (sub_ne_zero.mpr hne)
    (by positivity) (hd x w)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₁
  apply (mul_le_mul_iff_right₀ hvw).mp
  apply h₁.trans
  have h₂ : 2 * (U x + U v) + 5 * (U x + U w) ≤ 20 * (U v + U w) := by linarith
  linarith only [hd x v,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ hvw.le) (norm_nonneg (x-v))]

variable {φ : Velocity → ℝ}

theorem test_gradient (φ : Velocity → ℝ) (V : Configuration N) (i : Fin N) :
    particleGradient (fun W => ∑ j, φ (W j)) i V = gradient φ (V i) := by
  have he (x : Velocity) : (∑ j, φ (Function.update V i x j)) =
      φ x + ∑ j ∈ univ.erase i, φ (V j) := by
    rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
    exact congrArg (φ x + ·) (sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  simp only [particleGradient,he,gradient,fderiv_add_const]

theorem test_divergence (φ : Velocity → ℝ) (V : Configuration N) {i j : Fin N}
    (hne : i ≠ j) :
    particleDivergence (kacPairFlux (fun W => ∑ k, φ (W k)) i j) i V =
      velocityDivergence (field (gradient φ) (V j)) (V i) := by
  simp only [particleDivergence,kacPairFlux,test_gradient]
  simp only [particleGradient,Function.update_self,
    Function.update_of_ne hne.symm,velocityDivergence,field]

end FengWangKac.ShortPair
