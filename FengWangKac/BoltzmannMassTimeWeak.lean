import FengWangKac.BoltzmannMassTimeTransfer

/-! # Comparison with the finite one-sided weak norm -/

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

def lower := RightPeak.small / exp 1

theorem lower_pos : 0 < MassTime.lower := div_pos small_pos (exp_pos _)

theorem weak_budget (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A)
    (h : Witness u A s T ε Z₁) (hr : 0 < r) :
    Budget u A A s T r (ε / MassTime.lower^A) := by
  intro R hR τ d X hτ hd ht hx hi
  have hp := hr.trans_le hR.1
  have hc := lower_pos
  have hk : 0 < d / R^A := by positivity
  by_contra! hn
  have he : ε < (MassTime.lower*X)^A*(d/R^A) := by
    rw [Real.mul_rpow hc.le hx.le,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hn
    linarith only [hn]
  obtain ⟨t,ht',hm⟩ := h.select ha (mul_pos hc hx) hp hk he hτ
    (by rwa [div_mul_cancel₀ _ (by positivity)])
  rw [div_mul_cancel₀ _ (by positivity)] at ht'
  obtain ⟨w,hw⟩ := hi t ⟨ht'.1.le,ht'.2⟩
  have hy := exp_pos 1
  rw [show MassTime.lower*X/R = RightPeak.small/(R/(X/exp 1)) by
    unfold MassTime.lower; field_simp] at hm
  have hh := mul_le_mul_of_nonneg_left
    (RightPeak.sample (hl.density _ (hs.trans (hτ.trans ht'.1.le))) hp
      (by positivity : 0 < X/exp 1) hm w) hy.le
  have hh' : exp 1 * (X/exp 1 * R^2 / 4) = X*R^2/4 := by field_simp
  linarith only [hw,hh,hh',show 0 < X*R^2 by positivity]

theorem from_weak (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : A ∈ Ioo (0:ℝ) 1)
    (h : FiniteOnRight A u s) : Test u A s := by
  obtain ⟨ε,hε,T,hT,Z₁,hw⟩ := h
  have hc := lower_pos
  have hk : 0 < ε / MassTime.lower^A := by positivity
  refine ⟨A,⟨le_refl _,ha.2⟩,T,hT,_,hk,fun _ => ε / MassTime.lower^A,
    fun _ => hk.le,fun _ => weak_budget hl hs ha.1 hw (radius_pos _),fun n => ?_⟩
  simp [mul_comm]

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
