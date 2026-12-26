import FengWangKac.SharpSmoothProductStep

/-!
# The single-label moments at the initial time

The natural size of the centered ratio f/ρ - 1 is δ = h². Dividing
by this quantity gives uniform moments of every positive even order.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {f g : Velocity → ℝ} {p : ℕ} {δ C l L G H : ℝ}

theorem ratioMoment_of_bound (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hfc : Continuous f) (hgc : Continuous g)
    (hp : 0 < p) (he : Even p) (hd : 0 < δ)
    (hi : Integrable (fun v => |f v / g v - 1| ^ (p:ℝ) * g v))
    (hb : weightedNorm g (fun v => f v / g v - 1) p ≤ C * δ) :
    RatioMoment p f g δ (1 + C^p) := by
  let X := fun v => |f v / g v - 1| ^ (p:ℝ) * g v
  have hx : 0 ≤ ∫ v, X v := integral_nonneg fun v =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg.pos v).le
  have hw := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hb p
  rw [Real.rpow_inv_natCast_pow hx hp.ne',mul_pow] at hw
  have hX : (fun v => (1 + scaledRatio f g δ v ^ p) * g v) =
      fun v => g v + X v / δ^p := by
    funext v
    unfold scaledRatio X
    rw [Real.rpow_natCast,he.pow_abs,div_pow,add_mul,one_mul,div_mul_eq_mul_div]
  refine ⟨hf,hg,hfc,hgc,hp,he,hd,?_,?_⟩
  · rw [hX]
    exact hg.integrable.add'' (hi.div_const _)
  rw [hX,integral_add hg.integrable (hi.div_const _),integral_div,hg.mass]
  exact add_le_add le_rfl ((div_le_iff₀ (pow_pos hd p)).mpr hw)

theorem smooth_product_input (hl : 0 < l) (hL : 0 < L) (G H : ℝ)
    (hp : 0 < p) (he : Even p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Velocity → ℝ}, GaussianProfile l L f →
      Differentiable ℝ f → FluxBounds f G H → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      RatioMoment p f (smooth h f) (h^2) C := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  obtain ⟨C,hC,hb⟩ := smooth_ratios hl hL G H hp'
  refine ⟨1+C^p,by positivity,?_⟩
  intro f hf hd hu h hh hh'
  have hg := smooth_profile hl hL hf hd.continuous hh hh'
  obtain ⟨_,hi,hw⟩ := hb hf hd hu hh hh'
  have hn : 0 ≤ weightedNorm f (fun v => smooth h f v / f v - 1) p :=
    Real.rpow_nonneg (integral_nonneg fun v =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.pos v).le) _
  exact ratioMoment_of_bound hf.toPositiveDensity hg.toPositiveDensity hd.continuous
    (smooth_contDiff hd.continuous hh).continuous hp he (by positivity)
    hi ((le_add_of_nonneg_left hn).trans hw)

end FengWangKac.Sharp
