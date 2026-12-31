import FengWangKac.BoltzmannHSUwLimit
import FengWangKac.BoltzmannPairMean
import FengWangKac.BoltzmannHSLmFatou

/-! # Square-integrable centered kernels as limits of bounded centered kernels -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
variable {G : α × α → ℝ} {δ ε : ℝ}
def trim (H : α × α → ℝ) (n : ℕ) (z : α × α) :=
  if |H z| ≤ n then H z else 0

omit [MeasurableSpace α] in
theorem trim_abs (H : α × α → ℝ) (n : ℕ) (z : α × α) :
    |trim H n z| ≤ |H z| := by
  unfold trim
  split <;> simp

theorem trim_test (hh : Measurable H) (n : ℕ) : Test (trim H n) := by
  refine ⟨Measurable.ite (measurableSet_le hh.abs measurable_const) hh
    measurable_const,⟨n,fun z => ?_⟩⟩
  unfold trim
  split
  · assumption
  · simp

omit [MeasurableSpace α] in
theorem trim_limit (H : α × α → ℝ) (z : α × α) :
    Tendsto (fun n => trim H n z) atTop (𝓝 (H z)) := by
  obtain ⟨j,hj⟩ := exists_nat_ge |H z|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [trim,if_pos (hj.trans (Nat.cast_le.mpr hn))]

omit [IsProbabilityMeasure μ] in
theorem trim_tail (hh : Measurable H) (hi : MemLp H 2 (μ.prod μ)) :
    Tendsto (fun n => ∫ z, (H z - trim H n z)^2 ∂μ.prod μ) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := α × α) (μ := μ.prod μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hh.sub (trim_test hh n).meas).pow_const _).aestronglyMeasurable)
    hi.integrable_sq (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _),trim]
    split <;> simp [sq_nonneg]
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using
    ((trim_limit H z).const_sub (H z)).pow 2

theorem trimmed_ae (hc : Sums.Centered μ H) (hi : Integrable H (μ.prod μ)) :
    ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => Rosenthal.center μ (trim H n) z) atTop (𝓝 (H z)) := by
  have hm (n) := (trim_test hc.measurable n).meas
  have ht : Tendsto (fun n => ∫ z, trim H n z ∂μ.prod μ) atTop (𝓝 0) := by
    conv_rhs => rw [← hc.mean_zero hi]
    exact tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
      hi.abs (fun n => ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (trim_abs H n z))
      (ae_of_all _ (trim_limit H))
  have hr : ∀ᵐ x ∂μ, Tendsto (fun n => rowMean μ (trim H n) x) atTop (𝓝 0) := by
    filter_upwards [hi.prod_right_ae,hc.row] with x hx hx'
    conv_rhs => rw [← hx']
    exact tendsto_integral_of_dominated_convergence _
      (fun n => ((hm n).comp measurable_prodMk_left).aestronglyMeasurable)
      hx.abs (fun n => ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (trim_abs H n (x,y)))
      (ae_of_all _ fun y => trim_limit H (x,y))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
    Measure.quasiMeasurePreserving_snd.ae hr] with z hz hz'
  simpa only [sub_zero,add_zero] using (((trim_limit H z).sub hz).sub hz').add ht

theorem variance_eq (hh : Test H) (μ : Measure α) [IsProbabilityMeasure μ] :
    variance μ H = ∫ z, H z ^ 2 ∂μ.prod μ :=
  (integral_prod _ ((hh.pow 2).integ (μ.prod μ))).symm

theorem trim_variance (hc : Sums.Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (n : ℕ) :
    variance μ (Rosenthal.center μ (trim H n)) ≤ 4 * ∫ z, H z ^ 2 ∂μ.prod μ := by
  have ht := trim_test hc.measurable n
  refine (center_variance ht μ).trans ?_
  rw [variance_eq ht μ]
  refine mul_le_mul_of_nonneg_left (integral_mono ((ht.pow 2).integ _) hi.integrable_sq ?_)
    (by norm_num)
  intro z
  simp only [trim]
  split <;> simp [sq_nonneg]

theorem center_sub (hh : Test H) (hg : Test G) (μ : Measure α) [IsProbabilityMeasure μ]
    (z : α × α) :
    Rosenthal.center μ (fun x => H x - G x) z =
      Rosenthal.center μ H z - Rosenthal.center μ G z := by
  simp only [Rosenthal.center,Rosenthal.rowMean]
  rw [integral_sub ((row hh _).integ _) ((row hg _).integ _),
    integral_sub ((row hh _).integ _) ((row hg _).integ _),integral_sub (hh.integ _) (hg.integ _)]
  ring

theorem truncate_close (hc : Sums.Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (hδ : 0 < δ) :
    ∃ G : α × α → ℝ, Test G ∧ (∀ x y, G (x,y) = G (y,x)) ∧
      (∀ x, (∫ y, G (x,y) ∂μ) = 0) ∧ variance μ G ≤ 4 * (∫ z, H z ^ 2 ∂μ.prod μ) ∧
      Sums.Expected (μ.prod μ) (fun z => (H z - G z)^2) δ := by
  obtain ⟨n,hn⟩ := ((trim_tail hc.measurable hi).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 4))).exists
  have ht (j) := trim_test hc.measurable j
  have hs (x y : α) : trim H n (x,y) = trim H n (y,x) := by simp only [trim,hc.symmetry x y]
  refine ⟨_,center_test (ht n) μ,center_symm hs μ,center_zero (ht n) μ,trim_variance hc hi n,?_⟩
  let K := fun j z => trim H j z - trim H n z
  have hk (j) : Test (K j) := (ht j).sub (ht n)
  refine Viscosity.expected_frequently (fun j => (((center_test (hk j) μ).pow 2).integ _))
    (fun j => ae_of_all _ fun _ => sq_nonneg _) ?_ ?_
  · filter_upwards [trimmed_ae hc (hi.integrable (by norm_num))] with z hz
    simp only [K,center_sub (ht _) (ht n)]
    exact (hz.sub_const _).pow 2
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [← variance_eq (center_test (hk j) μ) μ]
  refine (center_variance (hk j) μ).trans ?_
  rw [variance_eq (hk j) μ]
  have hle : (∫ z, K j z ^ 2 ∂μ.prod μ) ≤ (∫ z, (H z - trim H n z)^2 ∂μ.prod μ) := by
    refine integral_mono ((hk j).pow 2 |>.integ _)
      ((hi.sub (memLp_two_iff_integrable_sq ((ht n).meas.aestronglyMeasurable) |>.mpr
        (((ht n).pow 2).integ _))).integrable_sq) ?_
    intro z
    simp only [K,trim]
    by_cases hz : |H z| ≤ n
    · simp only [if_pos hz,if_pos (hz.trans (Nat.cast_le.mpr hj)),le_refl]
    simp only [if_neg hz]
    split <;> simp [sq_nonneg]
  change (∫ z, (H z - trim H n z)^2 ∂μ.prod μ) < δ / 4 at hn
  linarith

end FengWangKac.Boltzmann.Continuation.Fluctuation
