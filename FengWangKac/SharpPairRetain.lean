import FengWangKac.SharpPairProbe

/-!
# Removing labels with a large row square

Remove a row and its matching column simultaneously. The retained test
stays symmetric and its global square can only decrease.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

variable {h : α × α → ℝ} {L K : ℝ} {U : Set α}

def heavy (μ : Measure α) (h : α × α → ℝ) (K m : ℝ) :=
  {x | K/m < ∫ y, h (x,y)^2 ∂μ}

def retain (U : Set α) (h : α × α → ℝ) := (Uᶜ ×ˢ Uᶜ).indicator h

omit [MeasurableSpace α] in
theorem retain_square (U : Set α) (h : α × α → ℝ) (z : α × α) :
    retain U h z ^ 2 ≤ h z ^ 2 := by
  by_cases hz : z ∈ Uᶜ ×ˢ Uᶜ
  · simp [retain,hz]
  rw [retain,indicator_of_notMem hz,zero_pow (by norm_num : 2 ≠ 0)]
  exact sq_nonneg _

namespace Probe

theorem meas_heavy (p : Probe a b h L) (μ : Measure α) [IsProbabilityMeasure μ] (K m : ℝ) :
    MeasurableSet (heavy μ h K m) :=
  measurableSet_lt measurable_const (((p.test.pow 2).int μ).meas)

theorem heavy_size (p : Probe a b h L) (hm : 0 < m) (K : ℝ) :
    K * (m * μ.real (heavy μ h K m)) ≤ testSize μ m h := by
  let U := heavy μ h K m
  let v (x : α) := ∫ y, h (x,y)^2 ∂μ
  have hv : Integrable v μ := ((p.test.pow 2).int μ).integ μ
  have hu : (∫ _ in U, K/m ∂μ) ≤ ∫ x, v x ∂μ := by
    refine (setIntegral_mono_on (integrable_const _) hv.integrableOn
      (p.meas_heavy _ _ _) (fun x hx => le_of_lt hx)).trans ?_
    exact setIntegral_le_integral hv (ae_of_all _ (fun x => integral_nonneg
      (fun y => sq_nonneg (h (x,y)))))
  rw [setIntegral_const,smul_eq_mul] at hu
  unfold testSize
  rw [integral_prod _ ((p.test.pow 2).integ _)]
  exact le_trans (le_of_eq (by change K * (m * μ.real U) = m^2 * (μ.real U * (K/m))
                               field_simp)) (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

theorem retain_probe (p : Probe a b h L) (hU : MeasurableSet U) :
    Probe a b (retain U h) L := by
  refine ⟨p.scale,p.meas.indicator (hU.compl.prod hU.compl),?_,?_,?_,?_,?_⟩
  · intro x y
    simp [retain,Set.indicator,p.symm y x,and_comm]
  · intro z
    by_cases hz : z ∈ Uᶜ ×ˢ Uᶜ
    · rw [retain,indicator_of_mem hz]; exact p.small z
    simp [retain,hz]
  · intro z hz
    exact p.good z (fun hw => hz (by simp [retain,Set.indicator,hw]))
  · intro z
    by_cases hz : z ∈ Uᶜ ×ˢ Uᶜ
    · simpa only [excess,retain,indicator_of_mem hz] using p.lower z
    simp [excess,retain,hz]
  · intro z hz
    have hu : z ∈ Uᶜ ×ˢ Uᶜ := by
      by_contra hh
      exact hz (indicator_of_notMem hh _)
    rw [retain,indicator_of_mem hu] at hz
    simpa only [excess,retain,indicator_of_mem hu] using p.upper z hz

theorem retain_size (p : Probe a b h L) (hU : MeasurableSet U) :
    testSize μ m (retain U h) ≤ testSize μ m h :=
  mul_le_mul_of_nonneg_left (integral_mono
    (((p.retain_probe hU).test.pow 2).integ _) ((p.test.pow 2).integ _) (retain_square U h))
    (sq_nonneg m)

theorem retain_rows (p : Probe a b h L) (hm : 0 < m) (hK : 0 < K) (x : α) :
    (∫ y, retain (heavy μ h K m) h (x,y)^2 ∂μ) ≤ K/m := by
  let U := heavy μ h K m
  by_cases hx : x ∈ U
  · have hz (y : α) : retain (heavy μ h K m) h (x,y) = 0 :=
      indicator_of_notMem (fun hc => hc.1 hx) _
    simp only [hz,zero_pow (by norm_num : 2 ≠ 0),integral_zero]
    positivity
  have hf (g : α × α → ℝ) (hg : Rosenthal.Test g) : Integrable (fun y => g (x,y)^2) μ :=
    ((hg.pow 2).comp (measurable_const.prodMk measurable_id)).integ μ
  refine (integral_mono (hf _ (p.retain_probe (p.meas_heavy μ K m)).test)
    (hf _ p.test) (fun y => retain_square U h (x,y))).trans ?_
  exact le_of_not_gt hx

end Probe
end FengWangKac.Sharp.Pair
