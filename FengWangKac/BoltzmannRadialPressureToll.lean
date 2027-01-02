import FengWangKac.BoltzmannRadialPressureLayer

/-! # A bounded correction covering every annulus meeting the radial center -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

def toll (d r : ℝ) := 32 - min 32 (4*r/d)

theorem toll_nonneg (d r : ℝ) : 0 ≤ toll d r := sub_nonneg.mpr (min_le_left _ _)

theorem toll_le (hd : 0 ≤ d) (hr : 0 < r) : toll d r ≤ 32 :=
  sub_le_self _ (le_min (by norm_num) (by positivity))

theorem toll_mono (hd : 0 ≤ d) (hr : 0 < r) :
    toll d (2*r) ≤ toll d r := by
  exact sub_le_sub_left (min_le_min le_rfl (div_le_div_of_nonneg_right
    (by linarith : 4*r ≤ 4*(2*r)) hd)) _

theorem toll_step (hr : 0 < r) (hl : r/4 < d) (hu : d < 4*r) :
    1 ≤ toll d r - toll d (2*r) := by
  have hd : 0 < d := by linarith
  have h₁ : 4*r/d ≤ 32 := (div_le_iff₀ hd).mpr (by linarith)
  have h₂ : 4*(2*r)/d ≤ 32 := (div_le_iff₀ hd).mpr (by linarith)
  rw [toll,toll,min_eq_right h₁,min_eq_right h₂]
  have hh := (one_le_div hd).mpr hu.le
  rw [show 4*(2*r)/d = 2*(4*r/d) by ring]
  linarith only [hh]

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
