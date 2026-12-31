import FengWangKac.BoltzmannHSUwStat

/-! # Exponential asymptotic control of positive excesses for square-integrable canonical kernels -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
variable {G : α × α → ℝ} {δ ε : ℝ}
open Sums

variable {G : α × α → ℝ} {δ ε : ℝ}

def cutoff (r : ℕ) (R : ℝ) := 2 * (factor * r * (3*R))

def excess (n : ℕ) (μ : Measure α) (H : α × α → ℝ) (K : ℝ) :=
  ∫ X, max (|stat n H X| - K) 0 ∂law μ n

def error (n r : ℕ) (μ : Measure α) (H : α × α → ℝ) (R : ℝ) :=
  max (excess n μ H (cutoff r R) - cutoff r R * (1/4)^r) 0

theorem cutoff_nonneg (r : ℕ) (hR : 0 ≤ R) : 0 ≤ cutoff r R := by
  have := factor_pos
  unfold cutoff
  positivity

omit [IsProbabilityMeasure μ] in
theorem excess_nonneg (n : ℕ) (μ : Measure α) (H : α × α → ℝ) (K : ℝ) :
    0 ≤ excess n μ H K :=
  integral_nonneg fun _ => le_max_right _ _

theorem excess_integrable (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (n : ℕ) (K : ℝ) :
    Integrable (fun X => max (|stat n H X| - K) 0) (law μ n) := by
  have h := (hc.pair_variance hi le_rfl n).1
  have hh := ((memLp_two_iff_integrable_sq hc.pairSum_meas.aestronglyMeasurable).mpr h).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  exact (((hh.const_mul _).abs.sub (integrable_const _)).sup (integrable_zero _ _ _))

theorem error_bound (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (r : ℕ)
    (hR : 0 < R) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ R^2) (hn : 2 ≤ n) :
    |error n r μ H R| ≤ 2 * R := by
  have hk := cutoff_nonneg r hR.le
  have hh := stat_expectation hc hi hR ha hn
  rw [error,abs_of_nonneg (le_max_right _ _)]
  refine max_le ((sub_le_self _ (by positivity)).trans ?_) (by positivity)
  exact (integral_mono (excess_integrable hc hi n _) hh.integrable
    (fun X => max_le (sub_le_self _ hk) (abs_nonneg _))).trans hh.le

theorem scalar_excess (hr : 2 ≤ r) (hM : 0 < M) (hz : |w| ≤ |z|) :
    max (|v| - 2 * M) 0 ≤ |v-w| + (2 * M / (2 * M)^(2*r)) * |z|^(2*r) := by
  have hv : |v| ≤ |v-w| + |z| :=
    (abs_sub_abs_le_abs_sub v w |> sub_le_iff_le_add.mp).trans (by gcongr)
  have hp : 0 ≤ 2 * M / (2 * M)^(2*r) * |z|^(2*r) := by positivity
  refine max_le ?_ (by positivity)
  by_cases hh : |z| ≤ 2 * M
  · linarith
  have hk : 0 < 2 * M := by positivity
  have hg : |z| ≤ 2 * M / (2 * M)^(2*r) * |z|^(2*r) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    obtain ⟨j,hj⟩ : ∃ j, 2 * r = j+1 := ⟨2*r-1,by omega⟩
    rw [hj,pow_succ,pow_succ]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le (le_of_not_ge hh) j)
      (mul_nonneg hk.le (abs_nonneg z))
    linarith only [this]
  linarith

theorem power_scale (r : ℕ) (hM : 0 < M) :
    2 * M / (2 * M)^(2*r) * M^(2*r) = 2 * M * (1 / 4)^r := by
  rw [mul_pow,div_mul_eq_mul_div,div_pow,one_pow]
  field_simp
  rw [pow_mul]
  norm_num

theorem bounded_excess (hr : 2 ≤ r)
    (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (hg : Test G)
    (hs : ∀ x y, G (x,y) = G (y,x)) (h₀ : ∀ x, (∫ y, G (x,y) ∂μ) = 0)
    (hδ : 0 < δ) (he : Expected (μ.prod μ) (fun z => (H z - G z)^2) (δ^2))
    (hM : 0 < M) (hn : 2 ≤ n)
    (hm : (∫ X, |normalized G X| ^ (2*r) ∂law μ n) ≤ M^(2*r)) :
    excess n μ H (2*M) ≤ 2*δ + 2*M*(1/4)^r := by
  have hh := stat_close hc hi hg hs h₀ hδ he hn
  have hn' : Integrable (fun X => |normalized G X| ^ (2*r)) (law μ n) := by
    simpa only [← abs_pow] using (((normalized_test (m := n) hg).pow (2*r)).integ
      (law μ n)).abs
  refine (integral_mono (excess_integrable hc hi n (2*M))
    (hh.integrable.add (hn'.const_mul (2 * M / (2 * M)^(2*r))))
    (fun X => scalar_excess hr hM (stat_bound hn hs X))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hh.integrable (hn'.const_mul _),integral_const_mul,← power_scale r hM]
  exact add_le_add hh.le (mul_le_mul_of_nonneg_left hm (by positivity))

theorem error_limit (hr : 2 ≤ r)
    (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (hR : 0 < R) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ R^2) :
    Tendsto (fun n => error n r μ H R) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨G,hg,hs,h₀,hv,he⟩ := truncate_close hc hi (pow_pos hδ 2)
  have hh : variance μ G < (3*R)^2 := by nlinarith only [hv,ha,sq_pos_of_pos hR]
  have hr' : 0 < r := by omega
  have := factor_pos
  filter_upwards [bounded_moments hr hg hs h₀ hh,eventually_ge_atTop 2] with n hm hn
  rw [Real.dist_eq,sub_zero,error,abs_of_nonneg (le_max_right _ _)]
  exact max_lt (sub_lt_iff_lt_add.mpr ((bounded_excess hr hc hi hg hs h₀ hδ he
    (by positivity) hn hm).trans_lt (add_lt_add_right (by linarith : 2 * (ε/3) < ε) _))) hε

theorem tested (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (r : ℕ) (R : ℝ) {F : (Fin n → α) → ℝ} (hF : Integrable F (law μ n))
    (hb : ∀ᵐ X ∂law μ n, F X ∈ Set.Icc (0:ℝ) 1) :
    |∫ X, stat n H X * F X ∂law μ n| ≤
      cutoff r R * (∫ X, F X ∂law μ n) + cutoff r R * (1/4)^r + error n r μ H R := by
  have hs := (hc.pair_variance hi le_rfl n).1
  have hstat : Integrable (stat n H) (law μ n) :=
    (((memLp_two_iff_integrable_sq hc.pairSum_meas.aestronglyMeasurable).mpr hs).integrable
      (by norm_num)).const_mul _
  have hg : Integrable (fun X => stat n H X * F X) (law μ n) :=
    by
      simp only [mul_comm (stat n H _)]
      exact hstat.bdd_mul' hF.aestronglyMeasurable
        (hb.mono fun X h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have he := excess_integrable hc hi n (cutoff r R)
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hg.abs
    ((hF.const_mul (cutoff r R)).add he) ?_).trans ?_)
  · filter_upwards [hb] with X h
    simp only [Pi.add_apply,abs_mul,abs_of_nonneg h.1]
    rw [← sub_le_iff_le_add',← sub_mul]
    refine (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ)) h.1).trans ?_
    exact mul_le_of_le_one_right (le_max_right _ _) h.2
  simp only [Pi.add_apply]
  rw [integral_add (hF.const_mul _) he,integral_const_mul,add_assoc]
  refine add_le_add le_rfl ?_
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

end FengWangKac.Boltzmann.Continuation.Fluctuation
