import FengWangKac.BoltzmannRightCostSchedule

/-! # A strict gain in the trace exponent from a one-sided time estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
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
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

theorem Watch.gain (h : Watch u s T δ α C)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hs : 0 ≤ s) (hT : s < T) (ha : 0 ≤ α) (hC : 0 < C)
    (he : -γ-2 < δ+ν₀*α) :
    ∃ j > -(γ+ν₀), ∃ K, Growth (u s) 0 K j := by
  have hA : 0 < -γ-2 := by linarith only [S.below]
  have hy := hA.trans he
  obtain ⟨b₁,hb₁,hb₂⟩ := exists_between ((div_lt_one hy).mpr he)
  have hp := (div_pos hA hy).trans hb₁
  obtain ⟨P₂,hp₂⟩ := MassTime.choose S.soft hb.exponent.1 rfl (by linarith) hb₂
  obtain ⟨M,hM,hm⟩ := h.supply P₂ hT ha hC ⟨hp,hb₂⟩ ((div_lt_iff₀' hy).mp hb₁).le
  have h' := version_limit hl
  obtain ⟨K,hK,hg⟩ := iterate_local h' (fun _ hy => version_density hl hy) hb P₂ hs hT hM
    hp₂ (P₃ := fun _ => 0) (fun _ => le_rfl)
    (fun n hn => Or.inr ((hm n hn).version hl hs))
  refine ⟨2+P₂.p,by linarith only [P₂.gain],K,RightPeak.congr ?_ (version_eq hl hs)⟩
  intro r hr _ hu
  obtain ⟨n,hn⟩ := MassTime.cover hr hu
  have hh := hg (n+1) s ⟨le_rfl,le_add_of_nonneg_right
    (span_pos P₂ (radius_pos _)).le⟩ r hr hn.1 hu
  simpa only [factorAt,Finset.sum_const_zero,Real.rpow_zero,one_mul] using hh

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
