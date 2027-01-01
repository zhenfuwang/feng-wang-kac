import FengWangKac.BoltzmannAdaptiveSeed

/-! # Returning to full balls at twice the cap radius -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

def Caps (u : ℝ → Velocity → ℝ) (κ ν₀ T a₀ K m : ℝ) (i : ℕ) : Prop :=
  ∀ r > (0:ℝ), a₀ ≤ 2^i*r → ∀ t ∈ Icc (0:ℝ) T, T-t ≤ (m*r)^ν₀/4 →
    ∀ y, sample (CapMass.cap r) (u t) y ≤ K*r^κ

theorem Caps.above (h : Caps u κ ν₀ T a₀ K m i) (hf : Density (u t))
    (hu : κ ≤ 3) (hν : 0 < ν₀) (hK : 1 ≤ K)
    (hm : 0 < m) (hr : 0 < r) (ha : a₀ ≤ 2^(i+1)*r) (ht : t ∈ Icc (0:ℝ) T)
    (ht' : T-t ≤ (m*(2*r))^ν₀/4) : Growth (u t) κ (16*K) r := by
  refine ⟨hf,by linarith,?_⟩
  intro a ha' y
  have hp := hr.trans_le ha'
  have h₂ : 0 < 2*a := by positivity
  have h₀ : a₀ ≤ 2^i*(2*a) := by
    rw [pow_succ,mul_assoc] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₁ := h (2*a) h₂ h₀ t ht (ht'.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hm.le) hν.le) (by norm_num))) y
  refine (returned hf h₂ le_rfl y).trans
    ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
  have h₃ : (2:ℝ)^κ ≤ 8 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (by norm_num)
  have := zero_lt_one.trans_le hK
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ K*a^κ by positivity)]

theorem Seed.large (h : Seed u κ ν₀ T U a₀ K ρ m) (hk : 0 < κ) (hf : Density (u t))
    (hr : a₀ ≤ r) (y : Velocity) : sample (CapMass.cap r) (u t) y ≤ K*r^κ :=
  (le_abs_self _).trans ((sample_unit hf (CapMass.probe_cap (h.radius.trans_le hr)) y).trans
    (h.coarse.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.radius.le hr hk.le)
      (zero_le_one.trans h.height))))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
