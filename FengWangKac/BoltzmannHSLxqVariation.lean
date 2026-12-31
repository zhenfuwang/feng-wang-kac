import FengWangKac.BoltzmannHSLxqEstimate

/-! # Continuity of each observed drift on bounded Fisher sublevels -/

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

theorem pair_variation (hf : Density f) (hg : Density g) (hi : FisherBound f I)
    (hj : FisherBound g J) (hγ : VerySoft γ) :
    Expected volume (fun p => factor γ (speed p) * ‖product f f p - product g g p‖)
      (((I^2 + 1) + (J^2 + 1)) * velocityL1 f g) := by
  let a := fun v => |f v - g v|
  have ha : Measurable a := (hf.measurable.sub hg.measurable).abs
  have he : Expected volume a (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hn (v : Velocity) : 0 ≤ a v := abs_nonneg _
  have h₁ := radial_bound ha hn he hf hi hγ one_pos
  have h₂ := radial_bound ha hn he hg hj hγ one_pos
  simp only [Real.one_rpow,one_mul] at h₁ h₂
  have h₂' : Expected volume (fun p : Pair => factor γ (speed p.swap) * product a g p.swap)
      ((J^2+1)*velocityL1 f g) := by
    rw [Measure.volume_eq_prod] at h₂ ⊢
    exact ⟨h₂.integrable.swap,(integral_prod_swap _).trans_le h₂.le⟩
  have hm : Measurable (fun p => factor γ (speed p)) :=
    (continuous_speed.measurable.pow_const _).mul continuous_speed.measurable
  have hmp (x : Velocity → ℝ) (hx : Density x) : Measurable (product x x) :=
    (hx.measurable.comp measurable_fst).mul (hx.measurable.comp measurable_snd)
  rw [add_mul]
  refine (h₁.add h₂').mono (hm.mul ((hmp f hf).sub (hmp g hg)).norm)
    (fun p => mul_nonneg (factor_nonneg _ (speed_nonneg _)) (norm_nonneg _)) (fun p => ?_)
  rw [speed_swap,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (factor_nonneg _ (speed_nonneg _))
  rw [Real.norm_eq_abs,product,product,
    show f p.1 * f p.2 - g p.1 * g p.2 =
     (f p.1 - g p.1) * f p.2 + (f p.2 - g p.2) * g p.1 by ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hg.nonneg _)]
  rfl

theorem pair_int (hp : SmoothProbe ψ K M) (hf : Density f) (hi : FisherBound f I)
    (hb : First b) (hγ : VerySoft γ) :
    Integrable (fun p => product f f p * pairStep (full b γ) ψ p) := by
  have hm : Measurable (product f f) :=
    (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  have hm' : Measurable (pairStep (full b γ) ψ) :=
    (((full b γ).measurable.mul (impact_meas hp.meas)).stronglyMeasurable.integral_prod_right'
      (ν := surface)).measurable
  exact (integrable_norm_iff (hm.mul hm').aestronglyMeasurable).mp
    (pair_majorant hp hf hi hb hγ one_pos).integrable

theorem flow_lip (hp : SmoothProbe ψ K M) (hf : Density f) (hg : Density g)
    (hi : FisherBound f I) (hj : FisherBound g J) (hb : First b)
    (hm : FirstMoment b) (hγ : VerySoft γ) :
    ‖flow (full b γ) f ψ - flow (full b γ) g ψ‖ ≤
      (K*angularCost b) * (((I^2 + 1) + (J^2 + 1)) * velocityL1 f g) := by
  rw [pairStep_integral (hp.toProbe.integrable hf hγ (inverse_rough hf hi) (sq_nonneg _) hm),
    pairStep_integral (hp.toProbe.integrable hg hγ (inverse_rough hg hj) (sq_nonneg _) hm),
    ← integral_sub (pair_int hp hf hi hb hγ) (pair_int hp hg hj hb hγ)]
  have hh := (pair_variation hf hg hi hj hγ).scale (mul_nonneg hp.nonneg (angularCost_nonneg b))
  refine (norm_integral_le_of_norm_le hh.integrable ?_).trans hh.le
  filter_upwards with p
  rw [← sub_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (angular_bound hp hb γ p) (norm_nonneg _)).trans_eq (by ring)

end Transport
end FengWangKac.Boltzmann
