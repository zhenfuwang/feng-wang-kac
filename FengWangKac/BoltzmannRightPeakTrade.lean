import FengWangKac.BoltzmannRightPeakShort

/-! # A scalar separation of small and large product defects -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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

/-- For every price on the angular loss, the complementary terms can be
controlled by a finite multiple of the quadratic defect. -/
theorem trade (he : 0 < ε) (hd : 0 < δ) (ha : δ < A) (hu : A ≤ 1) :
    ∃ k > (0:ℝ), ∀ z F G : ℝ, 0 < z → 0 < G → G ≤ F →
      (F-G)*z^δ ≤ ε*z^A*F ∨ z^2*(F+G) ≤ k*(F-G) := by
  let L := (ε⁻¹)^((A-δ)⁻¹)
  have hp : 0 < L := by unfold L; positivity
  have hh : 0 < A-δ := by linarith
  have hq : 0 ≤ 2-(A-δ) := by linarith
  have hl : L^(A-δ) = ε⁻¹ := Real.rpow_inv_rpow (by positivity) hh.ne'
  refine ⟨2*L^(2-(A-δ))/ε,by positivity,fun z F G hz hg hgf => ?_⟩
  have hf := hg.trans_le hgf
  by_cases hs : F-G ≤ ε*z^(A-δ)*F
  · left
    calc
      _ ≤ ε*z^(A-δ)*F*z^δ := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [show z^A = z^(A-δ)*z^δ by rw [← rpow_add hz,sub_add_cancel]]; ring
  right
  have hx : z ≤ L := by
    by_contra! hx
    have hw := Real.rpow_le_rpow hp.le hx.le hh.le
    rw [hl] at hw
    have h₁ := mul_le_mul_of_nonneg_left hw he.le
    rw [mul_inv_cancel₀ he.ne'] at h₁
    exact hs ((sub_le_self F hg.le).trans (le_mul_of_one_le_left hf.le h₁))
  have hv := Real.rpow_le_rpow hz.le hx hq
  have hz' : z^2 = z^(2-(A-δ))*z^(A-δ) := by
    rw [← Real.rpow_add hz,sub_add_cancel,rpow_two]
  calc
    _ = z^(2-(A-δ))*z^(A-δ)*(F+G) := by rw [hz']
    _ ≤ L^(2-(A-δ))*z^(A-δ)*(2*F) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) (by linarith)
        (by positivity) (by positivity)
    _ = (2*L^(2-(A-δ))/ε)*(ε*z^(A-δ)*F) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hs) (by positivity)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
