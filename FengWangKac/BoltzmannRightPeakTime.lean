import FengWangKac.BoltzmannRightPeakPowers

/-! # Integrated variation on an arbitrary subinterval of the weak peak estimate -/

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

theorem scaled_tail (h : TailBound s T (fun y => (Z₁ y)^A) ε)
    (hZ : ∀ y, 0 < Z₁ y) (hd : 0 < d) (hε : ε ≤ K)
    (hi : Ioc t τ ⊆ Ioc s T) :
    TailBound t τ (fun y => (d*Z₁ y)^A) (K*d^A) := by
  intro L hL
  have hp := Real.rpow_pos_of_pos hd A
  have hh : Ioc t τ ∩ {y | L < (d*Z₁ y)^A} ⊆ Ioc s T ∩ {y | L/d^A < (Z₁ y)^A} := by
    rintro y ⟨hy,hy'⟩
    refine ⟨hi hy,(div_lt_iff₀' hp).mpr ?_⟩
    rw [← Real.mul_rpow hd.le (hZ y).le]
    exact hy'
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hh
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) hL.le).trans ?_
  rw [← div_le_iff₀ hp,← div_mul_eq_mul_div]
  exact (h _ (div_pos hL hp)).trans hε

def timePrice (P₂ : Powers γ ν₀ A) := 1 + price 0 P₂.θ A

theorem time_pos (P₂ : Powers γ ν₀ A) : 0 < timePrice P₂ :=
  add_pos one_pos (price_pos P₂.theta_pos P₂.low)

theorem time_cost (P₂ : Powers γ ν₀ A) (hm : Measurable Z₁) (hZ : ∀ y, 0 < Z₁ y)
    (h : TailBound s T (fun y => (Z₁ y)^A) ε) (hd : 0 < d)
    (hK : 0 < K) (hε : ε ≤ K) (hi : Ioc t τ ⊆ Ioc s T)
    (ht : τ-t ≤ K*d^A) :
    Expected (volume.restrict (Ioc t τ)) (fun y => amplify d P₂.θ (Z₁ y))
      (timePrice P₂ * (K*d^A)) := by
  have h₁ : Expected (volume.restrict (Ioc t τ)) (fun _ => (1:ℝ)) (K*d^A) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc]
    exact max_le ht (by positivity)
  rw [timePrice,add_mul,one_mul]
  exact h₁.add (scaled_moment hm hZ P₂.theta_pos P₂.low (by positivity) hd ht
    (scaled_tail h hZ hd hε hi))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
