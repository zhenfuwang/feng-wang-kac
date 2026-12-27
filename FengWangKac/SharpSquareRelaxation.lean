import FengWangKac.SharpSquareVariance
import FengWangKac.SectionSixEquilibrium

/-! # Relaxation of exponential moments and a time-independent growth factor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

theorem distance_limit {A d r B : ℝ} (hd : 0 < d)
    (hu : SectionSix.EquilibriumBounds A d r B u) :
    Tendsto (fun t => velocityL1 (u t) maxwellian) atTop (𝓝 0) := by
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (half_pos hd)
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2 / 5)))).const_mul (SectionSix.distanceConstant A)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun t => velocityL1_nonneg (u t) maxwellian) ?_ he
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [Function.comp_apply,neg_mul] using (hu.distance t ht).1.trans (hu.distance t ht).2

theorem mgf_limit (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L g)
    (hu : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hd : Tendsto (fun t => velocityL1 (u t) g) atTop (𝓝 0)) (x : Velocity) :
    Tendsto (fun t => mgf (u t) x) atTop (𝓝 (mgf g x)) := by
  have he := hd.mul_const (2 * bound l L ((2:ℝ) • x))
  rw [zero_mul] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hε 2)),eventually_ge_atTop (0:ℝ)]
    with t ht ht'
  rw [Real.dist_eq]
  have hh := (continuity hl hL (hu _ ht') hg x).trans_lt ht
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [sq_abs])

def Growth (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ B > (1:ℝ), ∃ T > (0:ℝ), ∀ t, T ≤ t → ∀ {n : ℕ} (P : ℝ → Configuration n → ℝ),
    IsWeakKacSolution P → P 0 =ᵐ[volume] tensorDensity (u 0) →
      ENNReal.ofReal (B^n) ≤ secondMoment (P t) (u t)

theorem growth_of_relaxation (hl : 0 < l) (hL : 0 < L)
    (hu : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hd : Tendsto (fun t => velocityL1 (u t) maxwellian) atTop (𝓝 0))
    (he : ‖e‖ = 1) (hs : 2 < directional (u 0) e) : Growth u := by
  obtain ⟨x,hx⟩ := exceeds hl hL (hu 0 le_rfl) he hs
  have hh : mgf maxwellian ((2:ℝ) • x) < mgf (u 0) x ^ 2 := by
    rw [maxwellian_identity]
    exact pow_lt_pow_left₀ hx (exp_pos _).le (by decide)
  obtain ⟨l',hl',L',hL',hm,ha⟩ := common_maxwellian_bounds hl hL
  have ht := mgf_limit hl' hL' hm (fun t h => ha _ (hu t h)) hd ((2:ℝ) • x)
  obtain ⟨C,hC,hC'⟩ := exists_between hh
  have hp : 0 < C := by rw [maxwellian_identity] at hC; exact lt_trans (by positivity) hC
  obtain ⟨s,hb⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hC))
  refine ⟨mgf (u 0) x ^ 2 / C,(one_lt_div hp).mpr hC',max 1 s,by positivity,?_⟩
  intro t htt n P hP h₀
  have h₁ : 0 ≤ t := le_trans zero_le_one ((le_max_left _ _).trans htt)
  have hi := (gaussian hl hL (hu 0 le_rfl) x).1
  have hj := (gaussian hl hL (hu t h₁) ((2:ℝ) • x)).1
  refine le_trans ?_ (exponential_bound hP h₀ h₁ hi (hu t h₁).toPositiveDensity hj)
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (sq_nonneg _)
    (mgf_pos (hu t h₁).pos hj) (hb t ((le_max_right _ _).trans htt)).le) n

end FengWangKac.Sharp.Square
