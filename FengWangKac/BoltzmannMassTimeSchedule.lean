import FengWangKac.BoltzmannMassTimeHold

/-! # Nested time windows for the dyadic induction -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def exponent (P₂ : RightPeak.Powers γ ν₀ A) := A-P₂.p*P₂.q

theorem exponent_pos (P₂ : RightPeak.Powers γ ν₀ A) :
    0 < exponent P₂ := by unfold exponent; linarith only [P₂.gap,P₂.low]

def span (P₂ : RightPeak.Powers γ ν₀ A) (r : ℝ) :=
  (2*r)^(exponent P₂) / ((2:ℝ)^(exponent P₂)-1)

theorem span_pos (P₂ : RightPeak.Powers γ ν₀ A) (hr : 0 < r) :
    0 < span P₂ r :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (exponent_pos P₂)))

theorem span_add (P₂ : RightPeak.Powers γ ν₀ A) (hr : 0 < r) :
    span P₂ r + (2*r)^(exponent P₂) = span P₂ (2*r) := by
  have h := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (exponent_pos P₂))
  unfold span
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ 2*r)]
  field_simp
  ring

theorem fits (P₂ : RightPeak.Powers γ ν₀ A) (hr : 0 < r)
    (hR : R ∈ Icc r (2*r)) (ht : t ∈ Icc s (s+span P₂ r))
    (he : h ≤ R^(exponent P₂)) : t+h ≤ s+span P₂ (2*r) := by
  rw [← span_add P₂ hr,← add_assoc]
  exact add_le_add ht.2 (he.trans (Real.rpow_le_rpow (hr.trans_le hR.1).le
    hR.2 (exponent_pos P₂).le))

theorem fits_low (P₂ : RightPeak.Powers γ ν₀ A) (hR : 0 < R)
    (hK : 1 ≤ K) (hd : d ≤ 1) :
    d*R^A/(K*R^P₂.p)^P₂.q ≤ R^(exponent P₂) := by
  have hk := one_pos.trans_le hK
  rw [exponent,Real.rpow_sub hR,Real.rpow_mul hR.le]
  exact div_le_div₀ (by positivity) (mul_le_of_le_one_left (by positivity) hd)
    (by positivity) (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hK) (P₂.pos.trans P₂.high).le)

theorem fits_high (P₂ : RightPeak.Powers γ ν₀ A) (hH : 0 < H) :
    ∃ r₀ > (0:ℝ), ∀ R ∈ Ioo (0:ℝ) r₀, H*R^A ≤ R^(exponent P₂) := by
  have hp := mul_pos P₂.ppos (P₂.pos.trans P₂.high)
  refine ⟨(1/H)^((P₂.p*P₂.q)⁻¹),by positivity,fun R hR => ?_⟩
  have hr := hR.1
  have he := Real.rpow_le_rpow hr.le hR.2.le hp.le
  rw [Real.rpow_inv_rpow (by positivity) hp.ne'] at he
  rw [exponent,Real.rpow_sub hr,le_div_iff₀ (by positivity)]
  nth_rw 1 [mul_comm H]
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) ((le_div_iff₀' hH).mp he)

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
