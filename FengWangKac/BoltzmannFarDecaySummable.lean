import FengWangKac.BoltzmannFarDecayShell

/-! # Integrating the outer charge without an inverse moment hypothesis -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

def weight (x : Velocity) (f : Velocity → ℝ) (κ α : ℝ) (w : Velocity) :=
  ‖x-w‖^(-(κ+α))*f w + f w

theorem sum (hf : Density f) (hB : 1 ≤ B) (hk : 0 < κ) (hα : 0 < α)
    (hg : CapMass.Growth f a B κ) (hr : 0 < r) (hL : 0 < L) (ha : a ≤ L*r)
    (hu : L*r ≤ 1) (x : Velocity) :
    IntegrableOn (weight x f κ α) (closedBall x (L*r))ᶜ ∧
      r^α*(∫ w in (closedBall x (L*r))ᶜ, weight x f κ α w) ≤ toll B κ α * L^(-α) := by
  have ht := mul_pos hL hr
  have hi := potential_int hf ht (neg_nonpos.mpr (add_pos hk hα).le) x
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(L*r)) (by norm_num : (1:ℝ) < 2)
  have hh := shell hf hB hk hα hg ht ha ((div_lt_iff₀ ht).mp hn).le x
  refine ⟨hi.add hf.integrable.integrableOn,?_⟩
  unfold weight
  rw [integral_add hi hf.integrable.integrableOn]
  have he := (setIntegral_le_integral (s := (closedBall x (L*r))ᶜ) hf.integrable
    (ae_of_all _ hf.nonneg)).trans_eq hf.mass
  have hy : 1 ≤ (L*r)^(-α) := by
    rw [Real.rpow_neg ht.le]
    exact one_le_inv₀ (by positivity) |>.mpr (Real.rpow_le_one ht.le hu hα.le)
  have h₁ : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(-(κ+α))*f w) +
      (∫ w in (closedBall x (L*r))ᶜ, f w) ≤ toll B κ α * (L*r)^(-α) := by
    unfold toll
    linarith only [hh,he,hy]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ r^α)).trans_eq ?_
  rw [Real.mul_rpow hL.le hr.le,← mul_assoc _ (L^(-α)),mul_left_comm,
    ← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
