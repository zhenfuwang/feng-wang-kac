import FengWangKac.SharpSmoothRatios

/-!
# Transferring entropy through the smoothed density

The linear part of the squared ratio integrates to zero. Hence the
cost of changing the reference measure is of order four in the radius.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {f g : Velocity → ℝ} {h l L G H C : ℝ}

theorem renyi_two (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (fun v => |g v / f v - 1| ^ (2:ℝ) * f v)) :
    Integrable (renyiIntegrand 1 g f) ∧
    renyiMoment 1 g f = 1 + weightedNorm f (fun v => g v / f v - 1) 2 ^ 2 := by
  let X := fun v => |g v / f v - 1| ^ (2:ℝ) * f v
  have he : renyiIntegrand 1 g f = fun v => X v + 2 * g v - f v := by
    funext v
    have hp := hf.pos v
    unfold renyiIntegrand X
    rw [one_mul,exp_log (div_pos (hg.pos v) hp),Real.rpow_two,sq_abs]
    field_simp
    ring
  have hj := hi.add'' (hg.integrable.const_mul 2)
  have hx : 0 ≤ ∫ v, X v := integral_nonneg fun v =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le
  refine ⟨he.symm ▸ hj.sub hf.integrable,?_⟩
  rw [renyiMoment,he,integral_sub hj hf.integrable,integral_add hi (hg.integrable.const_mul 2),
    integral_const_mul,hf.mass,hg.mass,weightedNorm,← Real.rpow_mul_natCast hx]
  unfold X
  norm_num
  ring

theorem renyi_two_bound (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (fun v => |g v / f v - 1| ^ (2:ℝ) * f v))
    (hb : weightedNorm f (fun v => g v / f v - 1) 2 ≤ C * h^2) :
    Integrable (renyiIntegrand 1 g f) ∧ renyiDivergence 1 g f ≤ C^2 * h^4 := by
  obtain ⟨hi',he⟩ := renyi_two hf hg hi
  have hn : 0 ≤ weightedNorm f (fun v => g v / f v - 1) 2 :=
    Real.rpow_nonneg (integral_nonneg fun v =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le) _
  refine ⟨hi',?_⟩
  rw [renyiDivergence,div_one,he]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans
    (by linarith only [pow_le_pow_left₀ hn hb 2])

theorem smooth_renyi (hl : 0 < l) (hL : 0 < L) (G H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Velocity → ℝ}, GaussianProfile l L f →
      Differentiable ℝ f → FluxBounds f G H → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (Integrable (renyiIntegrand 1 (smooth h f) f) ∧
        renyiDivergence 1 (smooth h f) f ≤ C * h^4) ∧
      (Integrable (renyiIntegrand 1 f (smooth h f)) ∧
        renyiDivergence 1 f (smooth h f) ≤ C * h^4) := by
  obtain ⟨C,hC,hb⟩ := smooth_ratios hl hL G H (show 1 ≤ (2:ℝ) by norm_num)
  refine ⟨C^2,by positivity,?_⟩
  intro f hf hd hu h hh hh'
  have hg := smooth_profile hl hL hf hd.continuous hh hh'
  obtain ⟨hi,hj,he⟩ := hb hf hd hu hh hh'
  have hn (f g) (hf : PositiveDensity f) : 0 ≤ weightedNorm f g 2 :=
    Real.rpow_nonneg (integral_nonneg fun v =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le) _
  exact ⟨renyi_two_bound hf.toPositiveDensity hg.toPositiveDensity hi
    ((le_add_of_nonneg_right (hn _ _ hg.toPositiveDensity)).trans he),
    renyi_two_bound hg.toPositiveDensity hf.toPositiveDensity hj
    ((le_add_of_nonneg_left (hn _ _ hf.toPositiveDensity)).trans he)⟩

theorem smooth_entropy_transfer (hl : 0 < l) (hL : 0 < L) (G H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Velocity → ℝ}, GaussianProfile l L f →
      Differentiable ℝ f → FluxBounds f G H → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {N : ℕ} {F : Configuration N → ℝ}, 0 < N → EntropyPair F (tensorDensity (smooth h f)) →
      EntropyPair F (tensorDensity f) ∧ normalizedEntropy F (tensorDensity f) ≤
        2 * normalizedEntropy F (tensorDensity (smooth h f)) + C * h^4 := by
  obtain ⟨C,hC,hb⟩ := smooth_renyi hl hL G H
  refine ⟨C,hC,?_⟩
  intro f hf hd hu h hh hh' N F hN hF
  have hg := smooth_profile hl hL hf hd.continuous hh hh'
  obtain ⟨hi,he⟩ := (hb hf hd hu hh hh').1
  obtain ⟨hp,hr⟩ := entropy_change_of_reference hN zero_lt_one
    hg.toPositiveDensity hf.toPositiveDensity hi hF
  norm_num at hr
  exact ⟨hp,hr.trans (add_le_add le_rfl he)⟩

end FengWangKac.Sharp
