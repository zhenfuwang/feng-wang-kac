import FengWangKac.BoltzmannAccumulatedBudget

/-! # Starting height and time independent of the smallest tested radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

structure FrameData (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l κ j Q R C η δ T H h U X : ℝ) : Prop where
  params : Params b γ ν₀ l κ j Q R C η δ
  order : 0 < h
  index : h+κ = 3
  power : 1 < Q
  exponent : 0 < ν₀
  lag_eq : H = delay b h ν₀ Q C
  base : 1 ≤ U
  limit : U^(Q-1) ≤ X
  reserve : ∀ t ≥ (0:ℝ), Ready (u t) γ R
  start : ∀ M ≥ U, 0 ≤ edge T H h ν₀ η (M/2)
  range : ∀ M ≥ U, rad η h M ≤ 1

def Level (u : ℝ → Velocity → ℝ) (Z₂ : ℝ → ℝ) (T H h ν₀ η Q M : ℝ) : Prop :=
  ∀ t ∈ Ico (0:ℝ) T, edge T H h ν₀ η M ≤ t → tail M (u t) ≤ Z₂ t*M^(1-Q)

theorem frame (hp : Params b γ ν₀ l κ j Q R C η δ)
    (hh : 0 < h) (hk : h+κ = 3) (hQ : 1 < Q)
    (hν : 0 < ν₀) (he : H = delay b h ν₀ Q C)
    (ha : ∀ t ≥ (0:ℝ), Ready (u t) γ R) (ht : 0 < T) :
    ∃ U, FrameData b u γ ν₀ l κ j Q R C η δ T H h U (U^(Q-1)) := by
  have hη := hp.level
  have ha' := rad_zero hη hh
  have hv : Tendsto (fun M => (rad η h M)^ν₀) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hν.ne'] using ha'.rpow_const (p := ν₀) (Or.inr hν.le)
  have hi := hv.const_mul (H*ratio h ν₀)
  rw [mul_zero] at hi
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (1:ℝ)).and (ha'.eventually (ge_mem_nhds one_pos))).and
      (hi.eventually (ge_mem_nhds ht)))
  refine ⟨U,hp,hh,hk,hQ,hν,he,(hU U le_rfl).1.1,le_rfl,ha,?_,fun M hM => (hU M hM).1.2⟩
  intro M hM
  obtain ⟨⟨h, _⟩,hs'⟩ := hU M hM
  rw [edge,twice hη (one_pos.trans_le h),← mul_assoc]
  exact sub_nonneg.mpr hs'

namespace FrameData

variable (D₃ : FrameData b u γ ν₀ l κ j Q R C η δ T H h U X)
include D₃

theorem level : 1 ≤ X :=
  (Real.one_le_rpow D₃.base (by linarith only [D₃.power] : 0 ≤ Q-1)).trans D₃.limit

theorem delay : 0 < H :=
  D₃.lag_eq.symm ▸ delay_pos b D₃.order D₃.exponent D₃.params.positive Q

theorem initial (hl : S.Limit φ u)
    (hF : Covers u γ j ν₀ T (H*ratio h ν₀) a F₁)
    (hM : 0 < M) (hm : M ≤ U) :
    Level u (budget X (toll b Q C δ) F₁) T H h ν₀ η Q M := by
  intro t ht _
  have hx := one_pos.trans_le D₃.level
  have ht' := toll_pos b Q D₃.params.positive D₃.params.small
  have he := (Real.rpow_le_rpow hM.le hm (by linarith only [D₃.power] : 0 ≤ Q-1)).trans D₃.limit
  refine (tail_le_one (hl.density _ ht.1) hM).trans ?_
  rw [show 1-Q = -(Q-1) by ring,Real.rpow_neg hM.le,← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact he.trans (budget_lower hx ht' hF.nonneg ht.1)

end FrameData

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
