import FengWangKac.BoltzmannRightPeakPrice

/-! # Pairing the forward and reverse costs under the full collision law -/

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
variable {P₂ : Powers γ ν₀ A}

open Backward

theorem sym_drop (h : Split A δ ε k) (he : 0 < ε) (hk : 0 < k) (hf : PositiveDensity f)
    (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1) (ξ : Velocity) (x : Event) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤
      splitPrice f ξ r A δ ε k x + splitPrice f ξ r A δ ε k (reversal x) := by
  rcases le_total (product f f (after x)) (product f f (before x)) with hx|hx
  · exact le_add_of_le_of_nonneg (splitPrice_drop h he hk hf hr hd hu ξ x hx)
      (splitPrice_nn hf hr he hk _ _ _ _)
  · refine le_add_of_nonneg_of_le (splitPrice_nn hf hr he hk _ _ _ _) ?_
    have hh := splitPrice_drop h he hk hf hr hd hu ξ (reversal x) (by simpa using hx)
    rw [before_reverse,after_reverse] at hh
    exact le_trans (le_of_eq (by ring)) hh

theorem reverse_average {J : Event → ℝ} {W₀ : Rate} (hi : Integrable J W₀.law)
    (hh : ∀ x, 0 ≤ J x + J (reversal x)) : 0 ≤ ∫ x, J x ∂W₀.law := by
  have hr : Integrable (fun x => J (reversal x)) W₀.law :=
    W₀.reverse_preserving.integrable_comp_of_integrable hi
  have he : (∫ x, J (reversal x) ∂W₀.law) = ∫ x, J x ∂W₀.law :=
    W₀.reverse_preserving.integral_comp' J
  have hb : 0 ≤ (∫ x, J x + J (reversal x) ∂W₀.law) := integral_nonneg hh
  rw [integral_add hi hr,he] at hb
  linarith only [hb]

theorem split_flux {W₀ : Rate} (h : Split A δ ε k) (he : 0 < ε) (hk : 0 < k)
    (hf : PositiveDensity f) (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1)
    (hi : Integrable (Viscosity.difference f) W₀.law)
    (hj : Integrable (splitPrice f ξ₁ r A δ ε k) W₀.law) :
    -(∫ v, probe ξ₁ r v * Q W₀ f f v) ≤ ∫ x, splitPrice f ξ₁ r A δ ε k x ∂W₀.law := by
  let J := fun x => probe ξ₁ r (before x).1 * Viscosity.difference f x
  have hm : Measurable (fun x : Event => probe ξ₁ r (before x).1) :=
    (probe_meas ξ₁ r).comp measurable_fst.fst
  have hJ : Integrable J W₀.law := hi.bdd_mul hm.aestronglyMeasurable
    ⟨1,fun _ => probe_norm hr _ _⟩
  have hv := reverse_average (W₀ := W₀) (hJ.add hj) (fun x => by
    have hx := sym_drop h he hk hf hr hd hu ξ₁ x
    simp only [Pi.add_apply,J,Viscosity.difference,before_reverse,after_reverse]
    linarith only [hx])
  rw [integral_add' hJ hj] at hv
  rw [collision_test hi (probe_meas ξ₁ r) (probe_norm hr ξ₁)]
  rw [show (∫ x, J x ∂W₀.law) = _ from W₀.pair.law_integral J] at hv
  exact neg_le_iff_add_nonneg'.mpr hv

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
