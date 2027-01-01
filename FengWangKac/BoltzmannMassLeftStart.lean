import FengWangKac.BoltzmannMassLeftStep

/-! # Starting the iteration and passing exceptional scales -/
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
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem EndBound.mono (hb : EndBound u P₂ T r K) (h : K ≤ M) : EndBound u P₂ T r M := by
  intro t ht hw R hR hs hu
  exact (hb t ht hw R hR hs hu).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem EndBound.next (hl : S.Limit φ u)
    (hr : 0 < r) (hk : 1 ≤ K) (hb : EndBound u P₂ T (2*r) K) :
    EndBound u P₂ T r (8*K) := by
  intro t ht hw R _ hs' _
  have hm : span P₂ r ≤ span P₂ (2*r) := by
    rw [← span_add P₂ hr]
    exact le_add_of_nonneg_right (by positivity)
  exact coarse (hl.density _ ht.1) hr hk ⟨P₂.ppos,P₂.psub⟩
    (hb t ht (hw.trans hm)) hs'

theorem start (hl : S.Limit φ u)
    (P₂ : RightPeak.Powers γ ν₀ A) (n₀ : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ i ≤ n₀, EndBound u P₂ T (radius i) K := by
  have hr := radius_pos n₀
  have hp : 0 ≤ 2+P₂.p := by linarith only [P₂.ppos]
  refine ⟨((radius n₀)^(2+P₂.p))⁻¹,one_le_inv₀ (by positivity) |>.mpr
    (Real.rpow_le_one hr.le (radius_one _) hp),?_⟩
  intro i hi t ht _ R hR hs' hu
  rw [inv_mul_eq_div]
  exact (path_le hl hR hu ht.1).trans ((one_le_div
    (by positivity : 0 < radius n₀ ^ (2+P₂.p))).mpr
    (Real.rpow_le_rpow hr.le ((radius_anti hi).trans hs') hp))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
