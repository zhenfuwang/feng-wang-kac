import FengWangKac.KacFisherPropagationConvolution

/-!
# Positive polynomial peaks

On a prescribed compact ball there is a nonnegative, symmetric
polynomial with a strict maximum of one at the origin. Powers of
this polynomial concentrate there. Normalization is always taken
on the chosen ball, never on the whole configuration space.
-/

noncomputable section
open MeasureTheory Real Metric Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {R : ℝ} {Q : Configuration N → ℝ}

structure Peak (R : ℝ) (Q : Configuration N → ℝ) : Prop where
  radius : 0 < R
  polynomial : Q ∈ configurationAlgebra N
  nonneg : ∀ V, 0 ≤ Q V
  symmetric : Symmetric Q
  center : Q 0 = 1
  strict : ∀ V ∈ closedBall 0 R, V ≠ 0 → Q V < 1

private theorem sphere_polynomial (N : ℕ) :
    (fun V : Configuration N => ∑ i, ‖V i‖ ^ 2) ∈ configurationAlgebra N := by
  have he : (fun V : Configuration N => ∑ i, ‖V i‖^2) =
      ∑ i, ∑ k, (fun V : Configuration N => V i k)^2 := by
    ext V
    simp only [Finset.sum_apply,Pi.pow_apply,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [he]
  exact (configurationAlgebra N).sum_mem fun i _ => (configurationAlgebra N).sum_mem fun k _ =>
    (configurationAlgebra N).pow_mem (Algebra.subset_adjoin (Set.mem_range_self (i,k))) _

theorem peak_exists (N : ℕ) (hR : 0 < R) : ∃ Q : Configuration N → ℝ, Peak R Q := by
  let P := fun V : Configuration N => ∑ i, ‖V i‖^2
  have hp : P ∈ configurationAlgebra N := sphere_polynomial N
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Configuration N) R).exists_bound_of_continuousOn
    (configuration_smooth hp).continuous.continuousOn
  let A := |B| + 1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨fun V => (1 - P V * A⁻¹)^2,hR,?_,fun _ => sq_nonneg _,?_,?_,?_⟩
  · exact (configurationAlgebra N).pow_mem ((configurationAlgebra N).sub_mem
      (configurationAlgebra N).one_mem ((configurationAlgebra N).mul_mem hp
        ((configurationAlgebra N).algebraMap_mem A⁻¹))) _
  · intro σ V
    have h : P (V ∘ σ) = P V := Equiv.sum_comp σ (fun i => ‖V i‖^2)
    simp only [h]
  · simp [P]
  · intro V hV h
    obtain ⟨i,hi⟩ : ∃ i, V i ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    have hlo : 0 < P V :=
      (pow_pos (norm_pos_iff.mpr hi) 2).trans_le (Finset.single_le_sum
        (f := fun j => ‖V j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hup : P V < A := by
      have hb := hB V hV
      rw [Real.norm_of_nonneg hlo.le] at hb
      exact (hb.trans (le_abs_self _)).trans_lt (lt_add_one _)
    have h1 : 0 < P V * A⁻¹ := by positivity
    have h2 : P V * A⁻¹ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one ha).mpr hup
    exact pow_lt_one₀ (sub_nonneg.mpr h2.le) (sub_lt_self _ h1) (by decide)

namespace Peak

def mass (R : ℝ) (Q : Configuration N → ℝ) (n : ℕ) :=
  ∫ V in closedBall (0 : Configuration N) R, Q V ^ n

def kernel (R : ℝ) (Q : Configuration N → ℝ) (n : ℕ) (V : Configuration N) :=
  (mass R Q n)⁻¹ * Q V ^ n

theorem continuous (h : Peak R Q) : Continuous Q := (configuration_smooth h.polynomial).continuous

theorem lower (h : Peak R Q) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ d > (0:ℝ), ∀ n, d * c ^ n ≤ mass R Q n := by
  have hn : ∀ᶠ V in 𝓝 (0 : Configuration N), c < Q V :=
    h.continuous.continuousAt.eventually (lt_mem_nhds (h.center.symm ▸ hc'))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  let b := min R (r/2)
  have hpos : 0 < b := lt_min h.radius (half_pos hr)
  let D := closedBall (0 : Configuration N) b
  have hD : D ⊆ closedBall 0 R := closedBall_subset_closedBall (min_le_left _ _)
  have hd : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hpos).ne' measure_closedBall_lt_top.ne
  refine ⟨volume.real D,hd,fun n => ?_⟩
  have hi := (h.continuous.pow n).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 R)
  rw [← smul_eq_mul,← setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun V => pow_nonneg (h.nonneg _) _)
    (Eventually.of_forall fun _ => @hD _))
  refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
    (hi.mono_set hD) measurableSet_closedBall ?_
  intro V hV
  have hx : V ∈ ball (0:Configuration N) r := mem_ball.mpr
    ((mem_closedBall.mp hV).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
  exact pow_le_pow_left₀ hc.le (le_of_lt (hb hx)) _

theorem mass_pos (h : Peak R Q) (n : ℕ) : 0 < mass R Q n := by
  obtain ⟨d,hd,hl⟩ := h.lower (c := 1/2) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by positivity) (hl n)

theorem kernel_polynomial (h : Peak R Q) (n : ℕ) : kernel R Q n ∈ configurationAlgebra N :=
  (configurationAlgebra N).mul_mem ((configurationAlgebra N).algebraMap_mem _)
    ((configurationAlgebra N).pow_mem h.polynomial _)

theorem kernel_continuous (h : Peak R Q) (n : ℕ) : Continuous (kernel R Q n) :=
  (configuration_smooth (h.kernel_polynomial n)).continuous

theorem kernel_nonneg (h : Peak R Q) (n : ℕ) (V : Configuration N) : 0 ≤ kernel R Q n V :=
  mul_nonneg (inv_nonneg.mpr (h.mass_pos n).le) (pow_nonneg (h.nonneg _) _)

theorem kernel_symmetric (h : Peak R Q) (n : ℕ) : Symmetric (kernel R Q n) := by
  intro σ V
  rw [kernel,kernel,h.symmetric σ V]

theorem kernel_mass (h : Peak R Q) (n : ℕ) :
    (∫ V in closedBall (0 : Configuration N) R, kernel R Q n V) = 1 := by
  unfold kernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (h.mass_pos n).ne'

theorem kernel_small (h : Peak R Q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ V ∈ closedBall (0:Configuration N) R,
      δ ≤ ‖V‖ → kernel R Q n V ≤ ε := by
  let D := closedBall (0 : Configuration N) R ∩ {V | δ ≤ ‖V‖}
  by_cases hd : D.Nonempty
  · have hk : IsCompact D := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    obtain ⟨V,hV,hm⟩ := hk.exists_isMaxOn hd h.continuous.continuousOn
    have hne : V ≠ 0 := norm_pos_iff.mp (hδ.trans_le hV.2)
    obtain ⟨c,hc,hc'⟩ := exists_between (h.strict V hV.1 hne)
    have hc0 := (h.nonneg _).trans_lt hc
    obtain ⟨d,hd,hl⟩ := h.lower hc0 hc'
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (h.nonneg V) hc0.le)
      ((div_lt_one hc0).mpr hc)).div_const d
    rw [zero_div] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn W hW hδW
    refine le_trans ?_ (le_of_lt hn)
    rw [kernel,← div_eq_inv_mul,div_pow,div_div,mul_comm (c^n) d]
    exact div_le_div₀ (pow_nonneg (h.nonneg V) _) (pow_le_pow_left₀ (h.nonneg W) (hm ⟨hW,hδW⟩) n)
      (by positivity) (hl n)
  · exact Eventually.of_forall fun _ V hV hδV => (hd ⟨V,hV,hδV⟩).elim

end Peak
end FengWangKac.KacFisherPropagation
