import FengWangKac.BoltzmannRadialTraceNear

/-! # Cancellation by reversal for the radial bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

open Backward

theorem allowance_drop (h : Far A δ ε L) (he : 0 < ε) (ha : 0 < A) (hA : A ≤ 1)
    (hf : PositiveDensity f) (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1) (ξ : Velocity) (x : Event)
    (hx : product f f (after x) ≤ product f f (before x)) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤ allowance f ξ r A δ ε L x := by
  rcases le_or_gt (speed x.1) (L*r) with hs|hs
  · exact le_add_of_nonneg_of_le (mul_nonneg he.le (mixed_nn hf hr _ _ _ _))
      (near_drop hr ha hA ε ξ x hs hx)
  exact le_add_of_le_of_nonneg (far_drop hf hr hd hu h ξ x hs hx)
    (add_nonneg (mul_nonneg (by positivity) (mixed_nn hf hr _ _ _ _))
      (mul_nonneg (by positivity) (large_nn _ _ _ _ _)))

theorem sym_drop (h : Far A δ ε L) (he : 0 < ε) (ha : 0 < A) (hA : A ≤ 1) (hf : PositiveDensity f)
    (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1) (ξ : Velocity) (x : Event) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤
      allowance f ξ r A δ ε L x + allowance f ξ r A δ ε L (reversal x) := by
  rcases le_total (product f f (after x)) (product f f (before x)) with hx|hx
  · exact le_add_of_le_of_nonneg (allowance_drop h he ha hA hf hr hd hu ξ x hx)
      (allowance_nn hf hr he _ _ _ _ _)
  · refine le_add_of_nonneg_of_le (allowance_nn hf hr he _ _ _ _ _) ?_
    have hh := allowance_drop h he ha hA hf hr hd hu ξ (reversal x) (by simpa using hx)
    rw [before_reverse,after_reverse] at hh
    exact le_trans (le_of_eq (by ring)) hh

theorem flux_drop {W₀ : Rate} (h : Far A δ ε L) (he : 0 < ε) (ha : 0 < A) (hA : A ≤ 1)
    (hf : PositiveDensity f) (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1)
    (hi : Integrable (Viscosity.difference f) W₀.law)
    (hj : Integrable (allowance f ξ₁ r A δ ε L) W₀.law) :
    -(∫ v, probe ξ₁ r v * Q W₀ f f v) ≤ ∫ x, allowance f ξ₁ r A δ ε L x ∂W₀.law := by
  let J := fun x => probe ξ₁ r (before x).1 * Viscosity.difference f x
  have hm : Measurable (fun x : Event => probe ξ₁ r (before x).1) :=
    (probe_meas ξ₁ r).comp measurable_fst.fst
  have hJ : Integrable J W₀.law := hi.bdd_mul hm.aestronglyMeasurable
    ⟨1,fun _ => probe_norm hr _ _⟩
  have hv := reverse_average (W₀ := W₀) (hJ.add hj) (fun x => by
    have hx := sym_drop h he ha hA hf hr hd hu ξ₁ x
    simp only [Pi.add_apply,J,Viscosity.difference,before_reverse,after_reverse]
    linarith only [hx])
  rw [integral_add' hJ hj] at hv
  rw [collision_test hi (probe_meas ξ₁ r) (probe_norm hr ξ₁)]
  rw [show (∫ x, J x ∂W₀.law) = _ from W₀.pair.law_integral J] at hv
  exact neg_le_iff_add_nonneg'.mpr hv

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
