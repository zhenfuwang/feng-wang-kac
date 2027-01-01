import FengWangKac.BoltzmannSharpCoolingCollision
import FengWangKac.BoltzmannMorreyAbsorption
import FengWangKac.BoltzmannLogMorreyPressure

/-! # The sharp scaling of the singular loss at a maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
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
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Partial
variable {j₀ : ℕ} {k₀ : ℝ}

def cost (γ κ ν₀ B : ℝ) := Morrey.price γ + Morrey.shells κ ν₀*B + ((1:ℝ)/2)^γ

theorem cost_pos (hν : 0 < ν₀) (hB : 1 ≤ B) (γ κ : ℝ) : 0 < cost γ κ ν₀ B := by
  have hp := Morrey.price_nonneg γ
  have hs := Morrey.shells_pos κ hν
  unfold cost
  positivity

theorem balance (hM : 0 < M) (hk : k₀*(3-κ) = 1) :
    M*(M^(-k₀))^3 = (M^(-k₀))^κ := by
  rw [← Real.rpow_mul_natCast hM.le,← Real.rpow_mul hM.le]
  conv_lhs => lhs; rw [← Real.rpow_one M]
  rw [← Real.rpow_add hM]
  congr 1
  push_cast
  linarith only [hk]

theorem density (hf : LogSlice f c C a A L) : Density f :=
  ⟨hf.continuous.measurable,fun w => (hf.density.pos w).le,hf.density.integrable,hf.density.mass⟩

theorem loss_bound (hγ : VerySoft γ) (he : γ + κ = -ν₀) (hν : 0 < ν₀)
    (hκ : 0 < κ) (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : LogMorrey.AllCuts f κ B) (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) :
    loss γ f v ≤ cost γ κ ν₀ B * (f v)^(ν₀*k₀) := by
  have hp := hf.density.pos v
  have h₁ := hh.mass (density hf) hκ hB
  have hr : 0 < (f v)^(-k₀) := by positivity
  have h₂ := Morrey.loss_estimate hγ he hν hf.density hf.continuous zero_lt_one
    (zero_le_one.trans hB) (v := v) (fun t ht _ => by
      rw [Morrey.mass,localPart,integral_indicator measurableSet_closedBall]
      exact h₁.ball t ht v) hr hm
  have h₃ := compress hν he (le_refl 1) (zero_lt_one.trans_le hB) hr (M := f v) (d := 1)
    (by simpa using balance hp hk')
  rw [one_pow,div_one,one_mul,one_pow,div_one] at h₃
  refine h₂.trans ((add_le_add h₃ le_rfl).trans ?_)
  rw [← Real.rpow_mul hp.le,show -k₀ * -ν₀ = ν₀*k₀ by ring,cost,add_mul _ (((1:ℝ)/2)^γ)]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity : 0 ≤ ((1:ℝ)/2)^γ)
    (Real.one_le_rpow hv (mul_pos hν hk).le))

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
