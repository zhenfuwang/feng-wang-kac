import FengWangKac.BoltzmannRadialTraceBills
import FengWangKac.BoltzmannRadialTraceDrift

/-! # A uniform estimate for the local mass loss from a fixed budget -/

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

theorem drift_for (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A) (hc : 0 < c) :
    ∃ k > (0:ℝ), ∀ t ≥ 0, budget S φ t < ⊤ → ∀ r > 0, ∀ ξ : Velocity,
      -Backward.average (flux b γ (u t)) ξ r ≤
        k*r^2 * bill S φ t + c*((r⁻¹)^A*r^2) := by
  obtain ⟨ε,he,L,hL,h,n,hn,hh,hw⟩ := small_rates P₂ hb f hc
  refine ⟨envelopePrice A ε l D L n + 1,by positivity,fun t ht hx r hr ξ => ?_⟩
  refine (RadialTrace.drift hl ht (hf t ht) hb P₂ he hL h hn hx hr ξ).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg r)) ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_right hh (by positivity))

theorem travel (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A) (hc : 0 < c) :
    ∃ k > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ r > 0, ∀ H : ℝ, t-s ≤ H*r^A →
      ∀ ξ : Velocity, Backward.average (u s) ξ r ≤ Backward.average (u t) ξ r +
        (k*(∫ y in Ioc s t, bill S φ y) + c*H)*r^2 := by
  obtain ⟨k,hk,h⟩ := drift_for hl hf hb P₂ hc
  refine ⟨k,hk,fun s t hs hst r hr H hτ ξ => ?_⟩
  let B := c*((r⁻¹)^A*r^2)
  let Z := fun y => k*r^2 * bill S φ y + B
  have hv := (window S φ hs t).const_mul (k*r^2)
  have hw : IntegrableOn (fun _ => B) (Ioc s t) := integrable_const _
  refine RightPeak.balance hl hs hst hr ξ (Z₁ := Z) ⟨hv.add hw,?_⟩ ?_
  · unfold Z
    rw [integral_add hv hw,integral_const_mul,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le hst]
    have hB : 0 ≤ B := by unfold B; positivity
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ hB)) ?_
    unfold B
    rw [Real.inv_rpow hr.le]
    have hp : 0 < r^A := by positivity
    exact le_of_eq (by field_simp)
  · have hx : Ioc s t ⊆ Ioi (0:ℝ) := fun _ hy => hs.trans_lt hy.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hx (bill_finite S φ)] with y hy hy'
    exact h y (hs.trans hy.1.le) hy' r hr ξ

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
