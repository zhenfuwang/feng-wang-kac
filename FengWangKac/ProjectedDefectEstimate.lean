import FengWangKac.ProjectedDefectCenter
import FengWangKac.ProjectedDefectObservables
import FengWangKac.ProjectedDefectLaw
import FengWangKac.ProjectedDefectDivergence
import FengWangKac.SpatialProfile

/-!
# The projected defect estimate

Lemma 5.12 of Feng and Wang. Centering and exponential concentration
control the four empirical squares. The remaining derivative cost
integrates to a constant times 1/N. No score of the particle law is
required for the resulting bound.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac
namespace ProjectedDefect

variable {N : ℕ} {V : Configuration N} {c δ B D R K G H l L : ℝ}
  {f : Velocity → ℝ} {F : Configuration N → ℝ}

theorem field_bounds (G H l L : ℝ) (hl : 0 < l) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ 6 + G ≤ B ∧ ∀ (f : Velocity → ℝ), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → ∀ R : ℝ, 0 < R →
      BoundedField (smallMeanFlux f R) B := by
  obtain ⟨A,hA,h⟩ := small_velocity_pointwise G H L l hL.le hl
  let B := max 5 (max A (6 + G))
  have hb : 5 ≤ B := le_max_left _ _
  have ha : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B, by linarith, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro f hf hd hk R hR
  have hp := h f hk hf.integrable.aestronglyMeasurable
    (hf.upper.mono fun v hv => by rw [Real.norm_of_nonneg (hf.pos v).le]; exact hv) R hR
  refine ⟨hb, hk.smallMeanFlux_contDiff (hf.fluxWeight hl hL) hd.continuous
    (contDiff_logGradient hf.pos hd) R, fun v => (hp v).1.trans ha, ?_⟩
  intro v
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (hp v).2).trans
    (mul_le_mul_of_nonneg_right ha (bracket_pos v).le)

theorem fluctuation_estimate (B : ℝ) (hb : 0 < B) :
    ∃ E > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      {l L G H R : ℝ}, 0 < l → 0 < L → 0 < R → 6 + G ≤ B →
      GaussianProfile l L f → Differentiable ℝ f → FluxBounds f G H →
      BoundedField (smallMeanFlux f R) B → EntropyPair F (tensorDensity f) →
      Integrable (fun V => fluctuations f R V * F V) ∧
      (∫ V, fluctuations f R V * F V) ≤ E * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨A,hA,ha⟩ := bounded_empirical_norm_sq B hb
  obtain ⟨C,hC,hc⟩ := bounded_empirical_square B hb
  refine ⟨A + C + A + C, by positivity, ?_⟩
  intro N hN f F l L G H R hl hL hR hG hf hd h hj hF
  have hE := hf.exponentialEnergy hl hL
  have h₁ := ha hN f F (weightScore f) hf.toPositiveDensity hF
    h.weightScore_continuous.measurable
    (fun v => (h.weightScore_bound v).trans (by linarith))
    (h.weightScore_centered hd hf.pos hf.integrable)
  have h₂ := hc hN f F (radialWeightScore f) hf.toPositiveDensity hF
    h.radialWeightScore_continuous.measurable
    (fun v => (h.radialWeightScore_bound v).trans hG)
    (h.radialWeightScore_centered hd hf.pos hf.integrable)
  have h₃ := ha hN f F (smallMeanFlux f R) hf.toPositiveDensity hF
    hj.smooth.continuous.measurable
    (fun v => (le_add_of_nonneg_right (abs_nonneg _)).trans (hj.values v))
    (h.smallMeanFlux_centered hE R)
  have h₄ := hc hN f F (fun v => ⟪v,smallMeanFlux f R v⟫_ℝ) hf.toPositiveDensity hF
    (continuous_id.inner hj.smooth.continuous).measurable
    (fun v => (le_add_of_nonneg_left (norm_nonneg _)).trans (hj.values v))
    (h.radialSmallMeanFlux_centered hE hR)
  simp only [fluctuations, add_mul]
  have hab := h₁.1.add h₂.1
  have habc := hab.add h₃.1
  refine ⟨habc.add h₄.1, ?_⟩
  refine (integral_add habc h₄.1).trans_le (add_le_add ?_ h₄.2)
  refine (integral_add hab h₃.1).trans_le (add_le_add ?_ h₃.2)
  exact (integral_add h₁.1 h₂.1).trans_le (add_le_add h₁.2 h₂.2)

theorem integrable_parallel (hN : 0 < N) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hgood : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) (i : Fin N) :
    Integrable (fun V => parallelDensity f R i V * F V) := by
  let X := smoothParallelFlux f R c i
  have hX : ContDiff ℝ 1 X := contDiff_smoothParallelFlux hN hJ c i
  let D := fun V => (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * F V
  have hD : Integrable D := integrable_mul_lowEnergy hF hs
    ((continuous_particleDivergence hX i).add (hX.continuous.inner (hg.comp (continuous_apply i))))
  refine hD.congr ?_
  filter_upwards [hgood] with V hv
  by_cases hz : F V = 0
  · simp [D,hz]
  have hl := smoothParallelFlux_eq f R hN hc (hm.good hN (hv hz)).2 i
  unfold D X parallelDensity
  rw [particleDivergence_congr hl, hl.eq_of_nhds]

end ProjectedDefect
open ProjectedDefect

/-- Lemma 5.12. The constant is uniform in the truncation radius, the
particle count and the energy threshold. -/
theorem projected_defect_estimate (G H l L c : ℝ) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ) {K δ : ℝ},
      GaussianProfile l L f → ContDiff ℝ (1 + 1) f → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      MacroCoercive f c δ → (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) →
      ∀ R : ℝ, 0 < R →
      parallelDefect f R F ≤ C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨B,hB,hG,hfield⟩ := field_bounds G H l L hl hL
  obtain ⟨D,hD⟩ := exists_coefficientBound c B
  obtain ⟨E,hE,hfl⟩ := fluctuation_estimate B hB
  have hd := hD.pos
  refine ⟨D * E + 4 * D * B, by positivity, ?_⟩
  intro N hN f F K δ hf hcont h hF hs hm hgood R hR
  have hj := hfield f hf hcont h R hR
  obtain ⟨hq,hb⟩ := hfl hN f F hl hL hR hG hf (hcont.differentiable (by simp)) h hj hF
  have hi := integrable_parallel hN hF.integrable_left hs h.diff.continuous hj.smooth hc hm hgood
  rw [parallelDefect, ← integral_finset_sum _ (fun i _ => hi i), ← integral_div]
  have hq' := hq.const_mul D
  have hi' := hF.integrable_left.const_mul (4 * (D * B / N))
  refine (integral_mono_ae ((integrable_finset_sum univ (fun i _ => hi i)).div_const (N : ℝ))
    (hq'.add hi') ?_).trans ?_
  · filter_upwards [hF.nonneg,hgood] with V h₀ hv
    simp only [Pi.add_apply, ← sum_mul]
    by_cases hz : F V = 0
    · simp [hz]
    have hh := mul_le_mul_of_nonneg_right (average_bound hN hc hm (hv hz) hj hD) h₀
    convert hh using 1 <;> ring
  · refine (integral_add hq' hi').trans_le ?_
    rw [integral_const_mul, integral_const_mul, hF.mass]
    refine (add_le_add (mul_le_mul_of_nonneg_left hb hd.le) le_rfl).trans ?_
    simp only [div_eq_mul_inv]
    linarith only [mul_nonneg (show 0 ≤ 4 * D * B by positivity) hF.entropy_nonneg]

end FengWangKac
