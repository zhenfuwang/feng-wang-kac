import FengWangKac.BoltzmannHSEhScalar

/-! # Compact orthonormal frames and powers of clipped diagonal entries -/

noncomputable section
open Real Set
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ}
variable {H K : Hess} {e : Axes} {q : coeff}

/-- Orthonormal triples in velocity space. -/
def axes : Set Axes := {e | Orthonormal ℝ e}

theorem axes_nonempty : axes.Nonempty :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal⟩

theorem axes_isCompact : IsCompact axes := by
  have hc : IsClosed axes := by
    have he : axes = ⋂ i, ⋂ j,
        {e : Axes | ⟪e i, e j⟫_ℝ = if i = j then (1:ℝ) else 0} := by
      ext e
      simp only [axes, mem_setOf_eq, mem_iInter, orthonormal_iff_ite]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hk : IsCompact {e : Axes | ∀ i, e i ∈ Metric.closedBall (0:Velocity) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hk.of_isClosed_subset hc
  intro e he i
  rw [Metric.mem_closedBall, dist_zero_right, (show Orthonormal ℝ e from he).norm_eq_one i]

theorem diag_le (he : Orthonormal ℝ e) (H : Hess) (i : Fin 3) :
    |H (e i) (e i)| ≤ ‖H‖ := by
  have h₁ := (H (e i)).le_opNorm (e i)
  have h₂ := H.le_opNorm (e i)
  rw [he.norm_eq_one i, mul_one, Real.norm_eq_abs] at h₁
  rw [he.norm_eq_one i, mul_one] at h₂
  exact h₁.trans h₂

/-- Coefficients obtained by clipping the diagonal in the given frame. -/
def clip (H : Hess) (e : Axes) : coeff := fun i => max (H (e i) (e i)) 0

theorem clip_nonneg (H : Hess) (e : Axes) (i : Fin 3) : 0 ≤ clip H e i := le_max_right _ _

theorem clip_le (he : Orthonormal ℝ e) (H : Hess) (i : Fin 3) : clip H e i ≤ ‖H‖ :=
  max_le ((le_abs_self _).trans (diag_le he H i)) (norm_nonneg H)

def score (p : ℝ) (H : Hess) (e : Axes) := ∑ i, (clip H e i) ^ p

theorem score_continuous (hp : 0 ≤ p) :
    Continuous (fun z : Hess × Axes => score p z.1 z.2) := by
  apply continuous_finset_sum
  intro i _
  have h : Continuous (fun z : Hess × Axes => z.2 i) := (continuous_apply i).comp continuous_snd
  exact (((continuous_fst.clm_apply h).clm_apply h).max continuous_const).rpow_const
    (fun _ => Or.inr hp)

theorem score_nonneg (p : ℝ) (H : Hess) (e : Axes) : 0 ≤ score p H e :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (clip_nonneg H e i) _

theorem score_le (hp : 0 ≤ p) (he : Orthonormal ℝ e) (H : Hess) :
    score p H e ≤ 3 * ‖H‖ ^ p := by
  calc
    _ ≤ ∑ _ : Fin 3, ‖H‖ ^ p := Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (clip_nonneg H e i) (clip_le he H i) hp
    _ = _ := by simp

end FengWangKac.Boltzmann.Fisher.Hessian
