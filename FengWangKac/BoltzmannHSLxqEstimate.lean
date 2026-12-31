import FengWangKac.BoltzmannHSLxqAngle

/-! # Uniform sublinear action estimates for finite Fisher information -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

theorem pair_majorant (hp : SmoothProbe ψ K M) (hf : Density f) (hi : FisherBound f I)
    (hb : First b) (hγ : VerySoft γ) (hδ : 0 < δ) :
    Expected volume (fun p => ‖product f f p * pairStep (full b γ) ψ p‖)
      ((K*angularCost b) * (δ^(γ+3)*I^2 + δ^(γ+1))) := by
  have hh : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have h₀ := radial_bound hf.measurable hf.nonneg hh hf hi hγ hδ
  rw [mul_one] at h₀
  have hm : Measurable (product f f) :=
    (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  have hm' : Measurable (pairStep (full b γ) ψ) :=
    (((full b γ).measurable.mul (impact_meas hp.meas)).stronglyMeasurable.integral_prod_right'
      (ν := surface)).measurable
  refine (h₀.scale (mul_nonneg hp.nonneg (angularCost_nonneg b))).mono
    (hm.mul hm').norm (fun _ => norm_nonneg _) (fun p => ?_)
  have hn : 0 ≤ product f f p := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  rw [norm_mul,Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (angular_bound hp hb γ p) hn).trans_eq (by ring)

theorem probe_flow (hp : SmoothProbe ψ K M) (hf : Density f) (hi : FisherBound f I)
    (hb : First b) (hm : FirstMoment b) (hγ : VerySoft γ) (hδ : 0 < δ) :
    ‖flow (full b γ) f ψ‖ ≤ (K*angularCost b) * (δ^(γ+3)*I^2 + δ^(γ+1)) := by
  rw [pairStep_integral (hp.toProbe.integrable hf hγ (inverse_rough hf hi) (sq_nonneg _) hm)]
  exact (norm_integral_le_integral_norm _).trans (pair_majorant hp hf hi hb hγ hδ).le

theorem sublinear (hp : SmoothProbe ψ K M) (hb : First b) (hm : FirstMoment b)
    (hγ : VerySoft γ) (hε : 0 < ε) :
    ∃ L, 0 ≤ L ∧ ∀ g J, Density g → FisherBound g J →
      ‖flow (full b γ) g ψ‖ ≤ L + ε*J^2 := by
  have hh : 0 < γ+3 := by linarith [hγ.1]
  have hu : Tendsto (fun n => (K*angularCost b)*(fraction n)^(γ+3)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hh.ne',mul_zero] using
      (fraction_limit.rpow_const (Or.inr hh.le)).const_mul (K*angularCost b)
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  have hd := (fraction_range n).1
  exact ⟨(K*angularCost b)*(fraction n)^(γ+1),
    mul_nonneg (mul_nonneg hp.nonneg (angularCost_nonneg b)) (by positivity),
    fun g J hg hi => (probe_flow hp hg hi hb hm hγ hd).trans
      (by linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg J)])⟩

end Transport
end FengWangKac.Boltzmann
