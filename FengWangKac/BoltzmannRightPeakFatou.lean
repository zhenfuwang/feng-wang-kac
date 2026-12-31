import FengWangKac.BoltzmannMismatchIntegrated
import FengWangKac.BoltzmannRightPeakGlobal

/-! # Lower semicontinuity of the weighted mismatch under changes of collision law -/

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

open Fisher

def charge (b : Angular) (γ : ℝ) (g : Velocity → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (remainder 1 g x) ∂(full b γ).law

theorem events_eq (b : Angular) (γ : ℝ) (hg : Measurable g) :
    charge b γ g =
      ∫⁻ x, ENNReal.ofReal (full b γ x) * ENNReal.ofReal (remainder 1 g x) ∂events :=
  lintegral_withDensity_eq_lintegral_mul _
    (full b γ).measurable.ennreal_ofReal (Mismatch.measurable hg 1).ennreal_ofReal

theorem charge_lower (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t)) :
    charge b γ (u t) ≤ liminf (fun n =>
      charge (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) t)) atTop := by
  let seq := fun n => S.path (φ n) t
  have hc := hl.pointwise t ht
  have hp : ∀ᵐ p ∂volume, Tendsto (fun n => product (seq n) (seq n) p) atTop
      (𝓝 (product (u t) (u t) p)) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hc] with p h₁ h₂
    exact h₁.mul h₂
  have hx : ∀ᵐ e ∂events, Tendsto (fun n => product (seq n) (seq n) (before e))
      atTop (𝓝 (product (u t) (u t) (before e))) := Measure.quasiMeasurePreserving_fst.ae hp
  simp_rw [events_eq b γ (hl.density _ ht).measurable,
    fun n => events_eq (S.law (φ n)) (exponent γ (φ n)) (S.densities (φ n) ht).measurable]
  refine le_trans ?_ (lintegral_liminf_le (fun n =>
    (full (S.law (φ n)) (exponent γ (φ n))).measurable.ennreal_ofReal.mul
      (Mismatch.measurable (S.densities (φ n) ht).measurable 1).ennreal_ofReal))
  apply lintegral_mono_ae
  filter_upwards [hx,reversal_preserving.quasiMeasurePreserving.ae hx] with x h₁ h₂
  simp only [before_reverse] at h₂
  have hr : Tendsto (fun n => remainder 1 (seq n) x) atTop (𝓝 (remainder 1 (u t) x)) :=
    (((h₁.sub h₂).pow 2).div (h₁.add h₂)
      (add_pos (product_pos hf _) (product_pos hf _)).ne').const_mul _
  have hm := (S.full_limit x).comp hl.strict.tendsto_atTop
  exact (ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto _).comp hm)
    (Or.inr ENNReal.ofReal_ne_top) ((ENNReal.continuous_ofReal.tendsto _).comp hr)
    (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm.le

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
