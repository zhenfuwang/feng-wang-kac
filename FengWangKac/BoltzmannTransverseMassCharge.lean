import FengWangKac.BoltzmannTransverseMassSupply

/-! # Integrating the angular return and retaining one quarter of the loss -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def toll (D M B j : ℝ) (n : ℕ) (l ν₀ : ℝ) :=
  factor D M / ratio D M B j n l ν₀

def excess (f : Velocity → ℝ) (x : Velocity) (K X r M D l ν₀ Z : ℝ) (w : Velocity) :=
  factor D M/(X*K)^2 * sectionMass f x (X*K) r w - bandFloor l ν₀ * Z

theorem Partners.excess_bound (h : Partners f g x X M B j ρ)
    (hf : Density f) (hK : 1 ≤ K) (hr : 0 < r) (hρ : ρ ≤ (3*r)/(4*(X*K)*r))
    (hE : (∫ v in closedBall x (32*X*K*r), f v) ≤ 2*E) (hZ : 0 ≤ Z)
    (hz : ∀ v, ‖v-x‖ ≤ 32*X*K*r → sample (CapMass.cap r) f v ≤ 4^n*Z)
    (hl : 0 < l) (hD : 0 < D) (ν₀ : ℝ) :
    Expected volume (fun w => g w * excess f x K X r M D l ν₀ Z w)
      (toll D M B j n l ν₀/K^3 * E - bandFloor l ν₀/4 * Z) := by
  let s := ratio D M B j n l ν₀
  have hs : 0 < s := ratio_pos hD h.radius h.bound h.power n hl _
  have hX := h.size
  have he : 0 ≤ E := by linarith only [hE,
    show 0 ≤ ∫ v in closedBall x (32*X*K*r), f v from integral_nonneg hf.nonneg]
  rw [mul_assoc 32] at hE
  simp only [mul_assoc (32:ℝ) X K] at hz
  have ht := h.toDistribution.sections hf (one_le_mul_of_one_le_of_one_le hX hK)
    hr hρ hE hZ hz (by positivity : 0 < s*K/X)
  have hp := factor_pos hD h.radius
  have hb := bandFloor_pos hl ν₀
  have hu := ht.scale (by positivity : 0 ≤ factor D M/(X*K)^2)
  have hi := h.mass.integrable.const_mul (bandFloor l ν₀ * Z)
  have heq : (fun w => g w * excess f x K X r M D l ν₀ Z w) =
      fun w => factor D M/(X*K)^2 * (g w * sectionMass f x (X*K) r w) -
        (bandFloor l ν₀ * Z) * g w := by
    ext w
    unfold excess
    ring
  rw [heq]
  refine ⟨hu.integrable.sub hi,?_⟩
  rw [integral_sub hu.integrable hi,integral_const_mul (bandFloor l ν₀*Z)]
  have h₀ := hu.le.trans (absorb hX hK hD h.radius h.bound h.power hl he hZ
    (show s = ratio D M B j n l ν₀ from rfl))
  change _ ≤ factor D M / s / K^3 * E - _
  linarith only [h₀, mul_le_mul_of_nonneg_left h.amount
    (by positivity : 0 ≤ bandFloor l ν₀ * Z)]

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
