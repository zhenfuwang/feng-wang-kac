import FengWangKac.BoltzmannHSEwProduction

/-! # Weighted secant errors and the supporting functional -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}
open Approximation
variable {ψ : Velocity → ℝ} {m : ℕ} {seq seq' : ℕ → Velocity → ℝ}

def residual (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) (r : ℝ) :=
  ∫ v, sixth v * |error b γ f g r v|

theorem residual_bound (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) (v : Velocity) :
    ‖sixth v * |error b γ f g r v|‖ ≤
      2*|r| * (sixth v * bell C a v) +
        sixth v * bell (fluxConstant L C a b) (a/2/2) v := by
  unfold sixth
  rw [mul_assoc _ _ |error b γ f g r v|,norm_mul,Real.norm_of_nonneg (weight_pos v).le]
  exact (mul_le_mul_of_nonneg_left (error_bound hf hg hb hγ r v) (weight_pos v).le).trans_eq
    (by ring)

theorem residual_int (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Integrable (fun v => sixth v * |error b γ f g r v|) := by
  have ha := hf.bounds.decay
  have hi := ((sixth_bell ha C).const_mul (2*|r|)).add''
    (sixth_bell (half_pos (half_pos ha)) (fluxConstant L C a b))
  refine hi.mono' ?_ (ae_of_all _ (residual_bound hf hg hb hγ r))
  simp only [sixth,mul_assoc]
  exact weight_continuous.aestronglyMeasurable.mul (error_int hf hg hb hγ r).aestronglyMeasurable

theorem integral_test (h : SixthTest ψ K) (hf : LogSlice f c C a A L) :
    Integrable (fun v => ψ v * f v) :=
  h.integrable hf.continuous.measurable hf.bounds.decay (fun v =>
    (Real.norm_of_nonneg (hf.density.pos v).le).trans_le (hf.bounds.upper v))

theorem residual_test (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : SixthTest ψ K) (r : ℝ) :
    r * ((∫ v, ψ v*f v)-(∫ v, ψ v*g v)) - (∫ v, ψ v * softQ b γ f v) ≤
      K * residual b γ f g r := by
  have hs := ht.integrable (source_measurable hf b γ)
    (half_pos (half_pos hf.bounds.decay)) (soft_majorant hf hb hγ)
  have ha := integral_test ht hf
  have hd := integral_test ht hg
  rw [← integral_sub ha hd,← integral_const_mul,← integral_sub ((ha.sub' hd).const_mul r) hs,
    residual,← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((residual_int hf hg hb hγ r).const_mul K)
    (ae_of_all _ fun v => ?_)
  rw [← mul_sub,mul_left_comm r,← mul_sub,norm_mul,Real.norm_eq_abs (r*_ - _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht.bound v) (abs_nonneg _)

theorem WorkBound.tangent (hw : WorkBound b γ ν₀ K m) (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hr : 0 ≤ r) :
    r * (info f - info g) ≤ charge K m f + scale L * residual b γ f g r := by
  have h := to_datum hf h₁
  have ht := residual_test hf hg hb.folded hγ (test_bound h) r
  rw [contact h] at ht
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub_left (support h (to_datum hg h₂)) (info f)) hr
  linarith only [ht,hs,hw.production h hb hγ]

end FengWangKac.Boltzmann.Fisher.Weighted
