import FengWangKac.BoltzmannWindowMassClipped
import FengWangKac.BoltzmannWindowMassLeak

/-! # Simultaneous choices for return, loss and angular escape -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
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

/-- The parameters are fixed once and work at every positive terminal time. -/
structure Params (b : Angular) (γ ν₀ l κ j Q R C η δ : ℝ) : Prop where
  scale : γ+κ = -ν₀
  weight : 1 ≤ j
  match_order : j * ν₀ = 3
  positive : 0 < C
  level : 0 < η
  small : 0 < δ
  near : η*Morrey.price γ ≤ C
  distant : C*(2:ℝ)^(-ν₀) + δ*2^κ ≤ C
  width : 256*R*(2*(1+R))^3*δ ≤ η
  absorb : 4*b.betaTwo*(4*(3*C))*(2^Q+1) < reserve R l ν₀

theorem parameters (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hk : γ+κ = -ν₀) (hR : 0 < R) (Q : ℝ) :
    ∃ C η δ, Params b γ ν₀ l κ (3/ν₀) Q R C η δ := by
  have hn := hb.exponent.1
  have hh := reserve_pos hR hb.lower_pos ν₀
  have hp := b.second_pos
  let C := reserve R l ν₀ / (96*b.betaTwo*(2^Q+1))
  have hc : 0 < C := by unfold C; positivity
  have hm := Morrey.price_nonneg γ
  let η := C/(1+Morrey.price γ)
  have he : 0 < η := by unfold η; positivity
  have ha := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hn)
  have hw : 0 < C-C*(2:ℝ)^(-ν₀) := sub_pos.mpr (mul_lt_of_lt_one_right hc ha)
  let δ := min ((C-C*(2:ℝ)^(-ν₀))/2^κ) (η/(256*R*(2*(1+R))^3))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨C,η,δ,hk,(le_div_iff₀ hn).mpr (by linarith),div_mul_cancel₀ _ hn.ne',
    hc,he,hd,?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) he.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  · exact (le_sub_iff_add_le'.mp ((le_div_iff₀ (by positivity : 0 < (2:ℝ)^κ)).mp
      (show δ ≤ _ from min_le_left _ _)))
  · exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  · have hi : 96*b.betaTwo*(2^Q+1)*C = reserve R l ν₀ :=
      mul_div_cancel₀ _ (by positivity)
    linarith only [hi,hh]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
