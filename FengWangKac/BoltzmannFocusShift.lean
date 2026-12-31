import FengWangKac.BoltzmannHSEcuPosition
import FengWangKac.BoltzmannCapMassCriterion

/-! # Linear displacement bounds at a localized cap maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

structure Slope (n : ℕ) (C : ℝ) : Prop where
  size : 1 ≤ C
  step : ∀ a > (0:ℝ), ∀ h : Velocity, ‖h‖ ≤ a → ∀ x : Velocity,
    (square a (x-h)/square a x)^n-1 ≤ C*(‖h‖/a)

theorem slope_exists (n : ℕ) : ∃ C, Slope n C := by
  obtain ⟨C,hc,h⟩ := Kato.powers n
  refine ⟨C,hc,?_⟩
  intro a ha z hz x
  have h₁ := linear ha (show ‖z‖ ≤ 8*a by linarith) x
  have h₂ := linear (h := -z) ha (by rw [norm_neg]; linarith) x
  rw [norm_neg,← sub_eq_add_neg] at h₂
  refine (le_abs_self _).trans (h _ _ _ (by positivity)
    ((div_le_iff₀ ha).mpr (by linarith)) h₂ h₁ ?_).1
  have hx := square_pos ha x
  field_simp
  unfold square
  rw [norm_add_sq_real,norm_sub_sq_real]
  nlinarith [sq_nonneg (‖x‖*‖z‖)]

theorem Peak.shift (hx : Peak n (Q*r) r y f x) (hf : Density f) (hr : 0 < r)
    (hQ : 0 < Q) (hs : Slope n C) (hE : sample (CapMass.cap r) f x ≤ E) :
    ShiftBound (CapMass.cap r) f x r Q (C*E) := by
  intro h hh
  have ha := mul_pos hQ hr
  have h₁ := hx.move ha (x-h)
  rw [show x-h-y = x-y-h by abel] at h₁
  have hC := zero_lt_one.trans_le hs.size
  refine (sub_le_sub h₁ le_rfl).trans ?_
  rw [← sub_one_mul]
  refine (mul_le_mul (hs.step _ ha h hh (x-y)) hE
    (CapMass.cap_nonneg hf _ _) (by positivity)).trans_eq ?_
  ring

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
