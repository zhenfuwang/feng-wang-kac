import FengWangKac.BoltzmannLogPeakGlobal

/-! # Absorbing a slowly increasing exterior potential -/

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

structure Slack (π₁ : CapMass.Powers κ ν₀ j) (α : ℝ) : Prop where
  pos : 0 < α
  frozen : π₁.d+α < π₁.ℓ - 5*π₁.w
  angle : π₁.d+α < π₁.w*ν₀
  wait : π₁.d+α < ν₀-π₁.q*ν₀

theorem slack (π₁ : CapMass.Powers κ ν₀ j) : ∃ α, Slack π₁ α := by
  obtain ⟨x,hx,hy⟩ := exists_between (lt_min π₁.frozen_error
    (lt_min π₁.angle_error π₁.wait))
  obtain ⟨ha,hb,hc⟩ := (lt_min_iff.mp hy).imp_right (fun h => lt_min_iff.mp h)
  exact ⟨x-π₁.d,sub_pos.mpr hx,by linarith,by linarith,by linarith⟩

def excess (π₁ : CapMass.Powers κ ν₀ j) (C P ρ : ℝ) :=
  C*((ρ^(-π₁.w))^5/(ρ^(-π₁.ℓ)) + (ρ^(-π₁.w))^(-ν₀))*P

theorem small_excess (hs : Slack π₁ α) (C P : ℝ) :
    LowerOrder (fun ρ => excess π₁ C (P*ρ^(-α)) ρ) π₁.d := by
  have h₁ := (((Power.const C).mul (((Power.base (-π₁.w)).pow 5).div
    (Power.base (-π₁.ℓ)))).mul ((Power.const P).mul (Power.base (-α)))).small
    (δ := π₁.d) (by push_cast; linarith only [hs.frozen])
  have h₂ := (((Power.const C).mul (Power.nested (-π₁.w) (-ν₀))).mul
    ((Power.const P).mul (Power.base (-α)))).small (δ := π₁.d)
    (by linarith only [hs.angle])
  simpa only [excess,mul_add,add_mul] using h₁.add h₂

theorem variable_cost (hs : Slack π₁ α) (N C P : ℝ) :
    LowerOrder (fun ρ => loadAt π₁ N C (P*ρ^(-α)) ρ) π₁.d := by
  have hh := (π₁.small_errors N C (total 0 j κ)).add (small_excess hs C P)
  intro ε he
  filter_upwards [hh ε he] with ρ hρ
  refine le_trans (le_of_eq ?_) hρ
  unfold loadAt CapMass.expense CapMass.total excess
  ring

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
