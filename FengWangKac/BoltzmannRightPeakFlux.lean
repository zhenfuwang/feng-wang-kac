import FengWangKac.BoltzmannRightPeakIntegral
import FengWangKac.BoltzmannBackwardMonotone

/-! # Lower bound on the probe derivative with a variable collision frequency -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing

open Backward

def Frequency (γ δ : ℝ) (f : Velocity → ℝ) (K : ℝ) :=
  ∀ v, Expected volume (fun w => speed (v,w) ^ (γ+δ) * f w) K

theorem pair_estimate (hf : PositiveDensity f) (hm : Measurable f)
    (hn : 0 ≤ K) (hB : Frequency γ δ f K) (ξ₁ : Velocity) (hr : 0 < r) :
    Expected volume (Backward.pairWeight γ δ f ξ₁ r) (K * Backward.average f ξ₁ r) := by
  have he : Expected volume (fun v => probe ξ₁ r v * f v) (Backward.average f ξ₁ r) :=
    ⟨average_int hr hf.integrable ξ₁,le_rfl⟩
  have hp : Measurable (product f f) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hx : Measurable (Backward.pairWeight γ δ f ξ₁ r) :=
    ((continuous_speed.measurable.pow_const _).mul ((probe_meas ξ₁ r).comp measurable_fst)).mul hp
  rw [Measure.volume_eq_prod]
  refine Fisher.Temporal.joint hx (Backward.pair_nn hf _ _ _ _) (he.scale hn)
    (ae_of_all _ fun v => ?_)
  have hh := (hB v).scale
    (mul_nonneg (probe_pos ξ₁ r v).le (hf.pos v).le)
  rw [mul_comm K]
  convert hh using 1
  funext w
  unfold Backward.pairWeight product
  ring

theorem loss_bound (hb : PowerAngles b β ν₀ θ l D) (ha : ν₀ < δ)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hn : 0 ≤ K) (hB : Frequency γ δ f K) (ξ₁ : Velocity) (hr : 0 < r) :
    Expected (full b γ).law (Backward.loss f ξ₁ r δ)
      ((r⁻¹)^δ * angleMoment b δ * K * Backward.average f ξ₁ r) := by
  have hp := RightPeak.pair_estimate hf hm hn hB ξ₁ hr
  have hc : 0 ≤ (r⁻¹)^δ := by positivity
  let a := angleMoment b δ
  have he : Expected events (fun x => full b γ x * Backward.loss f ξ₁ r δ x)
      (a * ((r⁻¹)^δ * (K * Backward.average f ξ₁ r))) := by
    refine Fisher.Temporal.joint ((full b γ).measurable.mul (Backward.loss_meas hm ξ₁ r δ))
      (fun x => mul_nonneg ((full b γ).nonneg _) (Backward.loss_nn hf hr _ _ _))
      ((hp.scale hc).scale (angleMoment_nonneg b δ)) (ae_of_all _ fun p => ?_)
    have hq : Expected surface (fun σ => powerWeight b δ (dot (incoming p) σ)) a :=
      ⟨hb.power_integrable ha _,(angleMoment_eq b δ _).le⟩
    rw [mul_comm (angleMoment b δ)]
    refine (hq.scale (mul_nonneg hc (Backward.pair_nn hf γ δ ξ₁ r p))).mono
      ((((full b γ).measurable.mul (Backward.loss_meas hm ξ₁ r δ)).comp measurable_prodMk_left))
      (fun σ => mul_nonneg ((full b γ).nonneg _) (Backward.loss_nn hf hr _ _ _))
      (Backward.loss_le hf hr b γ δ ξ₁ p)
  change Expected (full b γ).pair.law _ _
  refine ⟨(full b γ).pair.law_integrable.mpr he.integrable,?_⟩
  rw [Jump.law_integral]
  exact he.le.trans_eq (by unfold a; ring)

theorem lower (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ)
    (hd : 0 < δ) (hu : δ ≤ 1) (ha : ν₀ < δ)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hn : 0 ≤ K) (hB : Frequency γ δ f K)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) (ξ₁ : Velocity) (hr : 0 < r) :
    -((r⁻¹)^δ * angleMoment b δ * K * Backward.average f ξ₁ r) ≤
      ∫ v, probe ξ₁ r v * flux b γ f v := by
  have h₀ : Density f := ⟨hm,fun v => (hf.pos v).le,hf.integrable,hf.mass⟩
  have hl := RightPeak.loss_bound hb ha hf hm hn hB ξ₁ hr
  refine ge_of_tendsto (flux_test_limit h₀ hb.folded hi (probe_meas ξ₁ r) (probe_norm hr ξ₁)) ?_
  filter_upwards [eventually_radius] with ε hε
  have hk := cutoff_frequency hb.folded hγ.nonpos hε.1 hε.2
  have hj := cutoff_transfer hl.integrable (Backward.loss_meas hm ξ₁ r δ) (cutoff_le b γ ε)
  have hc := cutoff_transfer hi (difference_meas hm) (cutoff_le b γ ε)
  refine le_trans (neg_le_neg (le_trans ?_ hl.le)) (cut_lower hf hk hc hr hd hu hj)
  have hm' : (cutoff b γ ε).law ≤ (full b γ).law :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (cutoff_le b γ ε x))
  exact integral_mono_measure hm' (ae_of_all _ (Backward.loss_nn hf hr ξ₁ δ)) hl.integrable

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
