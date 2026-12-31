import FengWangKac.BoltzmannCriticalScaling
import FengWangKac.BoltzmannContinuationRates

/-! # Uniform tail control on finite horizons -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

/-- This tests every available finite solution up to time T. It does not
require the existence of a solution on the entire interval. -/
def Tight (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T χ ρ : ℝ) : Prop :=
  ∀ ε > 0, ∃ L > 0, ∀ ⦃τ c C a A L' : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L' →
    ∀ t ∈ Icc 0 τ, Expected volume (high χ ρ L (u t)) ε

theorem bound_power (hf : PositiveDensity f) (hc : Continuous f)
    (hχ : 0 ≤ χ) (hρ : 1 < ρ) (hL : 0 < L) (hh : Expected volume (high χ ρ L f) 1) :
    Expected volume (fun w => (2*f w)^ρ) (2^ρ * (1 + L^(ρ-1)*1)) := by
  have hi : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have hj := (hh.add (hi.scale (by positivity : 0 ≤ L^(ρ-1)))).scale (by positivity : 0 ≤ (2:ℝ)^ρ)
  refine hj.mono (by fun_prop) (fun w => by have := hf.pos w; positivity) ?_
  intro w
  have hw := hf.pos w
  rw [Real.mul_rpow (by norm_num) hw.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases he : L ≤ bracket w^3 * f w
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [high,indicator_of_mem (show w ∈ {x | L ≤ bracket x^3 * f x} from he),weighted]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (bracket_ge_one w) hχ)
  refine le_add_of_nonneg_of_le (high_nonneg hf _ _ _ _) ?_
  have hl : f w ≤ L := (le_mul_of_one_le_left hw.le
    (one_le_pow₀ (bracket_ge_one w) (n := 3))).trans (le_of_not_ge he)
  have ha := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw.le hl (sub_nonneg.mpr hρ.le)) hw.le
  rwa [Real.rpow_sub_one hw.ne',div_mul_cancel₀ _ hw.ne'] at ha

theorem Tight.power (h : Tight b γ f T χ ρ) (hχ : 0 ≤ χ) (hρ : 1 < ρ) :
    ∃ B, ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
      ∀ t ∈ Icc 0 τ, Expected volume (fun w => (2*u t w)^ρ) B := by
  obtain ⟨L,hL,hh⟩ := h 1 one_pos
  refine ⟨2^ρ * (1 + L^(ρ-1)*1),?_⟩
  intro τ c C a A L' u hT h0 hu t ht
  exact bound_power (hu.slice t ht).density (hu.slice t ht).continuous hχ hρ hL
    (hh hT h0 hu t ht)

end Critical
end Continuation
end FengWangKac.Boltzmann
