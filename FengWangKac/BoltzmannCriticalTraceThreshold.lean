import FengWangKac.BoltzmannCriticalTraceExpense

/-! # Uniform thresholds with a polynomial trade between mass and potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

theorem load_le (π₁ : CapMass.Powers κ ν₀ j) (N : ℝ)
    (hc : 0 < C) (hr : 0 < ρ) (hp : P ≤ P₀) :
    loadAt π₁ N C P ρ ≤ loadAt π₁ N C P₀ ρ := by
  unfold loadAt CapMass.expense CapMass.total
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by positivity))) le_rfl

theorem threshold (hs : Slack π₁ α) (hν : 0 < ν₀) (hc : 0 < c)
    (hδ : 0 < δ) (hC : 0 < C) (hP : 0 < P) (N : ℝ) :
    ∃ r₀ ∈ Ioc (0:ℝ) 1, ∀ d ∈ Ioc (0:ℝ) r₀, ∀ ρ ∈ Ioc (0:ℝ) d,
      Ready π₁ N C (P*d^(-α)) c (δ*d^α) ρ ∧ 2*ρ ≤ ρ^π₁.q := by
  have he := ((Power.const 2).mul Power.linear).small (δ := π₁.q)
    (by linarith only [π₁.radius.2])
  have hh := ((π₁.ready N C 0 hν hc hδ).and he.unit).and
    (((variable_cost hs N C P) _ (half_pos hc)).and
      (exponential_small (by linarith only [hs.wait] : 0 < ν₀-π₁.q*ν₀-π₁.d-α)
        (by positivity : 0 < c*δ/8) j).unit)
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨min r 1,⟨lt_min hr one_pos,min_le_right _ _⟩,fun d hd ρ hρ => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h (show ρ ∈ Ioc (0:ℝ) r from
    ⟨hρ.1,hρ.2.trans (hd.2.trans (min_le_left _ _))⟩)
  have hp := hρ.1
  have hu := Real.rpow_le_rpow hp.le hρ.2 hs.pos.le
  refine ⟨⟨h₁.1,(load_le π₁ N hC hp (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hρ.2 (neg_nonpos.mpr hs.pos.le)) hP.le)).trans h₃,
      h₁.2.2.1,?_⟩,h₂⟩
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h₄
  rw [neg_sub,sub_eq_add_neg,Real.rpow_add hp]
  have hv := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ c*δ/8*ρ^(-(ν₀-π₁.q*ν₀-π₁.d)))
  linarith only [hv]

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
