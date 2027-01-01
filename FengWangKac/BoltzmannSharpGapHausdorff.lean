import FengWangKac.BoltzmannSharpGapCovers

/-! # Zero Hausdorff measure at the critical exponent itself -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem Fine.hausdorff (hf : Fine E₀ θ T) (hT : 0 ≤ T) (ha : 0 < a)
    (hl : E₀ ⊆ Icc a T) (hθ : 0 ≤ θ) : μH[θ] E₀ = 0 := by
  have ht : Tendsto (fun n => ENNReal.ofReal ((6:ℝ)^θ*stepSize 1 n)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((stepSize_limit 1).const_mul ((6:ℝ)^θ))
  refine le_antisymm (ge_of_tendsto' ht fun n => ?_) bot_le
  obtain ⟨R,hR,h⟩ := hf.covers hT ha hl (stepSize_range one_pos n).1
  choose F hs he using fun i => h _ (stepSize_range hR i)
  let r := stepSize R
  let U := fun (i : ℕ) (x : F i) => Metric.ball (x:ℝ) (3*r i)
  have ht' : Tendsto (fun i => ENNReal.ofReal (6*r i)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((stepSize_limit R).const_mul 6)
  have hm := Measure.hausdorffMeasure_le_liminf_sum θ E₀ _ ht' U
    (Eventually.of_forall fun i x => ball_ediam x (r i)) (Eventually.of_forall he)
  exact hm.trans (liminf_le_of_frequently_le (Eventually.frequently
    (Eventually.of_forall fun i => cover_price (stepSize_range hR i).1 hθ (hs i))))

theorem hausdorff (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) : μH[σ/ν₀] (singular u) = 0 := by
  obtain ⟨T,hT,a,ha,hl,hf⟩ := location H hb h
  exact hf.hausdorff hT.le ha hl (div_pos H.positive H.angle.1).le

/-- Intrinsic form in the kinetic and angular exponents. -/
theorem critical_null (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    μH[(-2-γ-ν₀)/ν₀] (singular u) = 0 := by
  obtain ⟨σ,k,H⟩ := Balance.make S.soft hc he
  rw [show -2-γ-ν₀ = σ by linarith [H.sum]]
  exact hausdorff H hb hl

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
