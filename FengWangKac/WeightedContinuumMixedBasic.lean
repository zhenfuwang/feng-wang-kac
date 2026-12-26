import FengWangKac.ContinuumIntegrability

/-!
# The mixed velocity and score moment

We represent the mixed moment by its three columns. This gives a
continuous linear operator on velocities and an integral formula for
each application, without differentiating the score.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Continuum

def mixedColumn (f : Velocity → ℝ) (p : Velocity → Velocity) (i : Fin 3) (v : Velocity) :=
  v i • (f v • p v)

/-- The score valued moment with one velocity coordinate contracted. -/
def mixedMap (f : Velocity → ℝ) (p : Velocity → Velocity) : Velocity →L[ℝ] Velocity :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (∫ v, mixedColumn f p i v)

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

theorem mixedMap_sum (f : Velocity → ℝ) (p : Velocity → Velocity) (w : Velocity) :
    mixedMap f p w = ∑ i, w i • (∫ v, mixedColumn f p i v) := by
  rw [mixedMap,ContinuousLinearMap.sum_apply]
  rfl

theorem Data.mixedColumn_int (h : Data f p D) (i : Fin 3) :
    Integrable (mixedColumn f p i) := by
  have hc : Continuous (fun v : Velocity => v i • p v) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).smul h.score
  have he : mixedColumn f p i = fun v => f v • (v i • p v) :=
    funext fun v => smul_comm _ _ _
  rw [he]
  refine h.integrable_weighted (by decide : 2 ≤ 4) hc (M := D) ?_
  intro v
  have hb := bracket_pos v
  rw [norm_smul]
  exact (mul_le_mul ((PiLp.norm_apply_le _ _).trans (norm_le_bracket v)) (h.growth v)
    (norm_nonneg _) hb.le).trans_eq (by ring)

private theorem mixed_sum (f : Velocity → ℝ) (p : Velocity → Velocity) (w v : Velocity) :
    ⟪v,w⟫_ℝ • (f v • p v) = ∑ i, w i • mixedColumn f p i v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,sum_smul]
  simp only [mixedColumn,mul_smul]
  rfl

theorem Data.mixedMap_int (h : Data f p D) (w : Velocity) :
    Integrable (fun v => ⟪v,w⟫_ℝ • (f v • p v)) := by
  simp_rw [mixed_sum]
  exact integrable_finset_sum _ fun i _ => (h.mixedColumn_int i).fun_smul _

theorem Data.mixedMap_apply (h : Data f p D) (w : Velocity) :
    mixedMap f p w = ∫ v, ⟪v,w⟫_ℝ • (f v • p v) := by
  simp_rw [mixed_sum]
  rw [mixedMap_sum,integral_finset_sum _ (fun i _ => (h.mixedColumn_int i).fun_smul (w i))]
  exact sum_congr rfl fun i _ => (integral_smul _ _).symm

end FengWangKac.Continuum
