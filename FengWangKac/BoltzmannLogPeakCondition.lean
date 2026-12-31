import FengWangKac.BoltzmannLogPeakBudget

/-! # Logarithmic growth of the truncated critical time integral -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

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

/-- Truncation at height 2^n costs at most a fixed multiple of n.
All auxiliary choices may depend on the starting time. -/
def LogBound (u : ℝ → Velocity → ℝ) (A s : ℝ) : Prop :=
  ∃ T > s, ∃ Z : ℝ → ℝ, Measurable Z ∧ (∀ t, 0 < Z t) ∧
    (∀ᵐ t ∂volume.restrict (Ioc s T), ∀ᵐ v ∂volume, u t v ≤ Z t) ∧
    ∃ K > (0:ℝ), ∀ n : ℕ, 0 < n → (∫ t in Ioc s T, trunc A Z n t) ≤ K*n

theorem from_finite (ha : 0 < A) (h : FiniteOnRight A u s) : LogBound u A s := by
  obtain ⟨ε,hε,T,hT,Z₁,hh⟩ := h
  have hi := one_pos.trans (increasing_gt ha)
  have hv := measureReal_nonneg (μ := (volume : Measure ℝ)) (s := Ioc s T)
  refine ⟨T,hT,Z₁,hh.meas,hh.pos,hh.height,volume.real (Ioc s T) + increasing A*ε,
    by positivity,fun n hn => ?_⟩
  have hh' := hh.tail.clipped (hh.meas.pow_const A)
    (fun t => Real.rpow_nonneg (hh.pos t).le _) (increasing_gt ha).le n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hh'.trans (by linarith only [le_mul_of_one_le_right hv hn'])

theorem to_test (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : A ∈ Ioo (0:ℝ) 1)
    (h : LogBound u A s) : Test u A s := by
  obtain ⟨T,hT,Z₁,hm,hz,hu,K,hK,h⟩ := h
  obtain ⟨b₁,hb,hb'⟩ := exists_between ha.2
  have hp := multiplier_pos f A b₁
  have hc := cost_pos (increasing_gt ha.1) (decreasing_mem hb).2
  exact ⟨b₁,⟨hb.le,hb'⟩,T,hT,_,mul_pos (mul_pos hp hc) hK,charge f s T A b₁ Z₁,
    charge_nn hz _ _ _ _ _,budget hl hs ha.1 hb hm hz hu,cost_sum ha.1 hb hm hz h f⟩

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
