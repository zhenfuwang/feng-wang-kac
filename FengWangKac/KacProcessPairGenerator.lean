import FengWangKac.KacProcessSplit

/-! # Uniform control of a single pair in the diffusion generator -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def contribution (φ : Configuration N → ℝ) (i j : Fin N) (V : Configuration N) :=
  fderiv ℝ φ V (increment i j (pairDrift N (V i - V j))) +
    (1/2:ℝ) * ∑ k, second φ V (column V i j k)

theorem contribution_zero (i j : Fin N) (h : V ∉ tsupport φ) : contribution φ i j V = 0 := by
  have hh : V ∉ tsupport (fderiv ℝ φ) := fun he => h (tsupport_fderiv_subset ℝ he)
  simp [contribution,second,fderiv_of_notMem_tsupport ℝ h,fderiv_of_notMem_tsupport ℝ hh]

theorem second_bound (h : ‖fderiv ℝ (fderiv ℝ φ) V‖ ≤ B) (U : Configuration N) :
    |second φ V U| ≤ B * ‖U‖^2 := by
  rw [second,← Real.norm_eq_abs,sq,← mul_assoc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem contribution_bound (hn : 0 < N) (i j : Fin N)
    (ha : ‖fderiv ℝ φ V‖ ≤ K) (hb : ‖fderiv ℝ (fderiv ℝ φ) V‖ ≤ B) :
    |contribution φ i j V| ≤ (8*K + 8*B) * cost (V i - V j) := by
  have hK := (norm_nonneg (fderiv ℝ φ V)).trans ha
  have hB := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) V)).trans hb
  unfold contribution
  refine (abs_add_le _ _).trans ?_
  rw [add_mul,mul_assoc,mul_assoc (8:ℝ) B]
  refine add_le_add ?_ ?_
  · rw [← Real.norm_eq_abs,mul_left_comm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ha (pair_drift hn i j _) (norm_nonneg _) hK)
  · rw [abs_mul,abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => second_bound hb (column V i j k))) (by norm_num :
        (0:ℝ) ≤ 1/2)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pair_quadratic hn V i j) hB)
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    ring

end FengWangKac.KacProcess
