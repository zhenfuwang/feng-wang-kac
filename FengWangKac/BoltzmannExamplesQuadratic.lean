import FengWangKac.BoltzmannExamplesPotential

/-! # Admissibility of every nondegenerate Gaussian with arbitrary mean -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Examples
open Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}

/-- The quadratic form may represent half the precision matrix in any orthonormal basis. -/
def quadratic (P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ) (w v : Velocity) := P (v-w) (v-w)

def gaussian (P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ) (w : Velocity) :=
  law (quadratic P w)

theorem coercive (hp : ∀ v, v ≠ 0 → 0 < P v v) :
    ∃ a > 0, ∀ v, a*‖v‖^2 ≤ P v v := by
  have hc : Continuous (fun v => P v v) := by fun_prop
  have he : (Metric.sphere (0 : Velocity) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMinOn he hc.continuousOn
  refine ⟨P x x,hp x (by rintro rfl; simp at hx),fun v => ?_⟩
  by_cases h : v = 0
  · simp [h]
  have ht : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Velocity) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have hh := hm ht
  change P x x ≤ P (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hh
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_inv,inv_mul_eq_div,le_div_iff₀
      (mul_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr h))] at hh
  rwa [sq]

theorem quadratic_derivative (P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ) (w : Velocity) :
    fderiv ℝ (quadratic P w) = fun v => (P + P.flip) (v-w) := by
  funext v
  have hv := (hasFDerivAt_id (𝕜 := ℝ) v).sub_const w
  have hd := (P.hasFDerivAt.comp v hv).clm_apply hv
  exact hd.fderiv

theorem gaussian_data (hp : ∀ v, v ≠ 0 → 0 < P v v) (w : Velocity) :
    Admissible (gaussian P w) := by
  obtain ⟨a,ha,h⟩ := coercive hp
  let S := P + P.flip
  have hn : 1 ≤ 1+‖w‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hs : Potential (quadratic P w) (a*‖w‖^2) (a/2) (‖S‖*(1+‖w‖)) := by
    refine ⟨by unfold quadratic; fun_prop,half_pos ha,by positivity,fun v => ?_,
      fun v => ?_,fun v => ?_⟩
    · exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (shift_bounds v w).1 ha.le])
        (h (v-w))
    · rw [quadratic_derivative,mul_assoc]
      refine (S.le_opNorm (v-w)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      linarith only [norm_sub_le v w,norm_le_bracket v,
        mul_le_mul_of_nonneg_left (bracket_ge_one v) (norm_nonneg w)]
    · have he : HasFDerivAt (fun v => (P + P.flip) (v-w)) S v :=
        S.hasFDerivAt.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const w)
      rw [quadratic_derivative,he.fderiv]
      change ‖S‖ ≤ _
      rw [mul_assoc]
      exact le_mul_of_one_le_right (norm_nonneg S) (one_le_mul_of_one_le_of_one_le hn
        (one_le_pow₀ (bracket_ge_one v)))
  exact ⟨_,_,_,hs.datum⟩

end Examples

end FengWangKac.Boltzmann
