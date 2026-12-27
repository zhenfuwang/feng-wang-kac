import FengWangKac.SharpCrossPropagation
import FengWangKac.FisherHardyField

/-! # Testing the full particle density with a radial field centered at another label -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower
open FisherHardy First
variable {n : ℕ} {F : Configuration n → ℝ} {i j : Fin n} {ε B I : ℝ}

def weight (m : ℕ) (i : Fin n) (V : Configuration n) :=
  cut m (Cross.other i V) * cutoff m (V i)

theorem weight_range (m : ℕ) (i : Fin n) (V : Configuration n) :
    weight m i V ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (cut_mem _ _).1 (fluxCutoff_nonneg _ _),
    (mul_le_of_le_one_left (fluxCutoff_nonneg _ _) (cut_mem _ _).2).trans (fluxCutoff_le_one _ _)⟩

theorem weight_compact (m : ℕ) (i : Fin n) : HasCompactSupport (weight m i) := by
  obtain ⟨e,he⟩ := exists_ne (0 : Velocity)
  have hc := Cross.lift_compact m i (X := fun v => cutoff m v • e) (cutoff_compact m).smul_right
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport _) from hc) ?_
  intro V hv
  apply subset_tsupport
  change cut m (Cross.other i V) • cutoff m (V i) • e ≠ 0
  rw [smul_smul]
  exact smul_ne_zero hv he

theorem weight_smooth (m : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ (weight m i) :=
  ((cut_smooth m).comp (Cross.other_smooth i)).mul
    ((cutoff_smooth m).comp (contDiff_apply ℝ Velocity i))

theorem weight_gradient (hB : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B)
    (m : ℕ) (i : Fin n) (V : Configuration n) :
    ‖particleGradient (weight m i) i V‖ ≤ B := by
  simp only [particleGradient,weight,Cross.other,Function.update_idem,Function.update_self]
  rw [gradient,fderiv_const_mul ((cutoff_smooth m).differentiable (by simp) _),
    map_smulₛₗ,starRingEnd_apply,star_trivial,norm_smul,Real.norm_of_nonneg (cut_mem _ _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _).2).trans (hB _ _)

def radial (ε : ℝ) (i j : Fin n) (V : Configuration n) := field ε (V j) (V i)

theorem radial_smooth (he : 0 < ε) (i j : Fin n) : ContDiff ℝ ∞ (radial ε i j) := by
  have hd := (contDiff_apply ℝ Velocity i (n := ∞)).sub (contDiff_apply ℝ Velocity j)
  exact (((hd.norm_sq ℝ).add contDiff_const).inv (fun _ => by positivity)).smul hd

theorem radial_coercive (he : 0 < ε) (hij : i ≠ j) (V : Configuration n) :
    ‖radial ε i j V‖^2 ≤ particleDivergence (radial ε i j) i V := by
  have hh : particleDivergence (radial ε i j) i V =
      velocityDivergence (field ε (V j)) (V i) := by
    simp only [particleDivergence,particleGradient,radial,Function.update_of_ne hij.symm,
      Function.update_self,velocityDivergence]
  rw [hh]
  exact (norm_field_sq he _ _).trans (divergence_lower he _ _)

end FengWangKac.Sharp.Lower
