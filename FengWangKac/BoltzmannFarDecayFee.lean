import FengWangKac.BoltzmannFarDecayDiscount

/-! # Summable decay in the far collision comparison -/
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

def factor (G C : ℝ) := (10000000*128*2 + 128*128*16^3 + C)*G

theorem factor_pos (hG : 0 < G) (hc : 0 ≤ C) : 0 < factor G C := by
  unfold factor
  positivity

theorem fee_bound (ha : 1 ≤ A) (hz : A ≤ Z) (hν : ν₀ ∈ Ioo (0:ℝ) 1)
    (hg : 0 ≤ G) (hc : 0 ≤ C) (he : 0 ≤ E) (hu : U ≤ E * Z^ν₀) :
    fee G A (A^6) (Z^3) (C*E) E U ν₀ ≤ factor G C * E * A^(-ν₀) := by
  have ha' := zero_lt_one.trans_le ha
  have hz' := ha'.trans_le hz
  have h₁ : A^5/A^6 ≤ A^(-ν₀) := by
    rw [show A^5/A^6 = A^(-1:ℝ) by rw [Real.rpow_neg_one]; field_simp]
    exact Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg hν.2.le)
  have h₂ : A/Z^3 ≤ A^(-ν₀) := by
    apply le_trans (b := A^5/A^6) _ h₁
    have ht := (pow_le_pow_left₀ ha'.le hz 3)
    have hu' := (pow_le_pow_right₀ ha (by decide : 2 ≤ 3)).trans ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ A^5)]
  have h₃ : U*(Z^3)^(-ν₀) ≤ E*A^(-ν₀) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (Z^3)^(-ν₀))).trans ?_
    rw [mul_assoc,← Real.rpow_natCast_mul hz'.le,← Real.rpow_add hz']
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.rpow_le_rpow_of_nonpos ha' hz
      (neg_nonpos.mpr hν.1.le))) he
    apply Real.rpow_le_rpow_of_exponent_le (ha.trans hz)
    push_cast
    linarith only [hν.1]
  unfold fee variationCost factor
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hg he),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg hc he) hg),
    mul_le_mul_of_nonneg_left h₃ hg]

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
