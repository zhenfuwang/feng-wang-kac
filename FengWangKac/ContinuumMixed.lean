import FengWangKac.ContinuumIntegrability

/-!
# Sign of the mixed pair term

Expansion by the cross-product identity gives the sum of squared
column means of the weighted velocity-score tensor, minus the square
of its trace. The trace vanishes by the energy constraint.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

private theorem mean_square (g : Velocity → Velocity) (hc : Continuous g) (hi : Integrable g) :
    Integrable (fun z : Velocity × Velocity => ⟪g z.1,g z.2⟫_ℝ) (volume.prod volume) ∧
      (∫ z : Velocity × Velocity, ⟪g z.1,g z.2⟫_ℝ ∂volume.prod volume) = ‖∫ v, g v‖ ^ 2 := by
  have hj : Integrable (fun z : Velocity × Velocity => ⟪g z.1,g z.2⟫_ℝ) (volume.prod volume) := by
    refine (hi.norm.mul_prod hi.norm).mono'
      ((hc.comp continuous_fst).inner (hc.comp continuous_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have he (x : Velocity) : (∫ v, ⟪x,g v⟫_ℝ) = ⟪x,∫ v, g v⟫_ℝ :=
    (innerSL ℝ x).integral_comp_comm hi
  refine ⟨hj,?_⟩
  rw [integral_prod _ hj]
  simp_rw [he,real_inner_comm (∫ v, g v)]
  rw [he,real_inner_self_eq_norm_sq]

private def column (f : Velocity → ℝ) (p : Velocity → Velocity) (k : Fin 3) (v : Velocity) :=
  f v • (p v k • v)

private theorem column_bound (h : Data f p D) (k : Fin 3) :
    Continuous (column f p k) ∧ Integrable (column f p k) := by
  have hc : Continuous (fun v => p v k • v) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp h.score).smul continuous_id
  refine ⟨h.density.smul hc,h.integrable_weighted (by decide : 2 ≤ 4) hc (M := D) ?_⟩
  intro v
  have hd := h.constant
  have hv := bracket_pos v
  rw [norm_smul]
  exact (mul_le_mul ((PiLp.norm_apply_le _ _).trans (h.growth v)) (norm_le_bracket _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem mixed_eq (f : Velocity → ℝ) (p : Velocity → Velocity) (v w : Velocity) :
    pairInner f (offDiagonal p ∘ Prod.swap) (offDiagonal p) (v,w) =
      (∑ k, ⟪column f p k v,column f p k w⟫_ℝ) - (⟪v,p v⟫_ℝ * f v) * (⟪w,p w⟫_ℝ * f w) := by
  change ⟪cross w (p v),cross v (p w)⟫_ℝ * f v * f w = _
  rw [cross_inner,real_inner_comm v w,real_inner_comm v (p v)]
  have he : ⟪p v,p w⟫_ℝ = ∑ k, p w k * p v k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [he,sub_mul,sub_mul,mul_sum,sum_mul,sum_mul]
  congr 1
  · apply sum_congr rfl
    intro k _
    simp only [column,real_inner_smul_right,real_inner_smul_left]
    ring
  · ring

/-- Positivity of the mixed term uses only the trace constraint. -/
theorem mixed_nonneg (h : Data f p D) (hz : Centered f p) :
    0 ≤ ∫ z, pairInner f (offDiagonal p ∘ Prod.swap) (offDiagonal p) z ∂volume.prod volume := by
  let g := fun k (z : Velocity × Velocity) => ⟪column f p k z.1,column f p k z.2⟫_ℝ
  let d := fun v => ⟪v,p v⟫_ℝ * f v
  have hg (k : Fin 3) := mean_square _ (column_bound h k).1 (column_bound h k).2
  have he : pairInner f (offDiagonal p ∘ Prod.swap) (offDiagonal p) =
      fun z => (∑ k, g k z) - d z.1 * d z.2 := funext fun z => mixed_eq f p z.1 z.2
  have hi : ∀ k ∈ univ, Integrable (g k) (volume.prod volume) := fun k _ => (hg k).1
  have hd : (∫ v, d v) = 0 := hz.trace
  have hid : Integrable d := h.trace_int
  rw [he,integral_sub (integrable_finset_sum _ hi) (hid.mul_prod hid),
    integral_prod_mul d d,hd,zero_mul,sub_zero,integral_finset_sum _ hi]
  apply sum_nonneg
  intro k _
  exact le_trans (sq_nonneg _) (hg k).2.symm.le

end FengWangKac.Continuum
