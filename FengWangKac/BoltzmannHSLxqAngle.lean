import FengWangKac.BoltzmannHSLxpProject
import FengWangKac.BoltzmannHSLxbLimit

/-! # Single probe angular and inverse-square estimates -/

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

theorem angular_bound (hp : SmoothProbe ψ K M) (hb : First b) (γ : ℝ) (p : Pair) :
    ‖pairStep (full b γ) ψ p‖ ≤ (K*angularCost b)*factor γ (speed p) := by
  have hf : Lip (tensorDensity (N := 1) ψ) K := by
    rw [show tensorDensity (N := 1) ψ = fun V => ψ (V 0) by funext V; simp [tensorDensity]]
    refine ⟨hp.nonneg,hp.regular.continuous.comp (continuous_apply _),fun V W => ?_⟩
    rw [Real.norm_eq_abs]
    exact (hp.bound _ _).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (V-W) 0) hp.nonneg)
  have hh := step_bound (hf.pull (observe 1)) (Fin.succ_ne_zero 0) hb γ
    (pairInsert (0:Fin 1) p 0)
  rw [tagged_step,pair_extract] at hh
  simpa [tensorDensity] using hh

theorem inverse_product (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (he : Expected volume f K) (hg : Density g) (hi : FisherBound g J) :
    Expected volume (fun p : Pair => (speed p^2)⁻¹ * product f g p) (J^2*K) := by
  rw [Measure.volume_eq_prod]
  have hm : Measurable (product f g) :=
    (hf.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  refine Temporal.joint ((continuous_speed.measurable.pow_const (2:ℕ)).inv.mul hm)
    (fun p => mul_nonneg (by positivity) (mul_nonneg (hn _) (hg.nonneg _)))
    (he.scale (sq_nonneg _)) (.of_forall fun v => ?_)
  rw [mul_comm]
  convert (inverse_rough hg hi v).scale (hn v) using 1
  funext w
  rw [show speed (v,w) = speed (w,v) from speed_swap (w,v)]
  simp only [speed,relative,product,inverse]
  ring

theorem radial_bound (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (he : Expected volume f K) (hg : Density g) (hi : FisherBound g J)
    (hγ : VerySoft γ) (hδ : 0 < δ) :
    Expected volume (fun p : Pair => factor γ (speed p) * product f g p)
      ((δ^(γ+3)*J^2 + δ^(γ+1))*K) := by
  have hm : Measurable (product f g) :=
    (hf.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  have hh (p : Pair) : 0 ≤ product f g p := mul_nonneg (hn _) (hg.nonneg _)
  have hp : Expected volume (product f g) K := by
    rw [Measure.volume_eq_prod]
    refine Temporal.joint hm hh he (.of_forall fun x => ?_)
    simp only [product]
    exact ⟨hg.integrable.const_mul _,by rw [integral_const_mul,hg.mass,mul_one]⟩
  have ha := (inverse_product hf hn he hg hi).scale
    (Real.rpow_nonneg hδ.le (γ+3))
  have hb := hp.scale (Real.rpow_nonneg hδ.le (γ+1))
  have hm' : Measurable (fun p => factor γ (speed p)) :=
    (continuous_speed.measurable.pow_const _).mul continuous_speed.measurable
  refine ((ha.add hb).trans (le_of_eq (by ring))).mono (hm'.mul hm)
    (fun p => mul_nonneg (factor_nonneg _ (speed_nonneg _)) (hh p)) (fun p => ?_)
  exact (mul_le_mul_of_nonneg_right (factor_split hγ hδ (speed_nonneg p))
    (hh p)).trans_eq (by ring)

end Transport
end FengWangKac.Boltzmann
