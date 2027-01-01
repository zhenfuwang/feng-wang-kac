import FengWangKac.BoltzmannRibbonPatchReturn

/-! # A strict angular loss from uniform local tail control -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

def Level (f : Velocity → ℝ) (κ δ η J r : ℝ) :=
  ∀ x e, (∫ v in plate x e J r, Superlevel.excess (δ*r^(κ-3)) f v) ≤ η*J^2*r^κ

/-- The time exceptional set may depend on the radius. -/
def Thin (u : ℝ → Velocity → ℝ) (s T κ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ η > (0:ℝ), ∃ J ≥ (1:ℝ), ∀ r > (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), Level (u t) κ δ η J r

structure Margin (l D ν₀ G ε δ η J ξ : ℝ) : Prop where
  cut : 0 < δ
  ratio : 1 ≤ J
  discount : 0 < ξ
  budget : G*(π*4/3*δ)+D*512*η + ξ ≤ bandFloor l ν₀*ε

theorem prepare (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hε : 0 < ε) (hw : Thin u s T κ) :
    ∃ δ η J ξ, Margin l D ν₀ G ε δ η J ξ ∧ ∀ r > (0:ℝ),
      ∀ᵐ t ∂volume.restrict (Ioc s T), Level (u t) κ δ η J r := by
  let a := bandFloor l ν₀*ε/4
  have ha : 0 < a := div_pos (mul_pos (bandFloor_pos hb.lower_pos _) hε) (by norm_num)
  have hG := zero_lt_one.trans_le hg.size
  have hD := hb.upper_pos
  let δ := a/(G*(π*4/3))
  have hδ : 0 < δ := by unfold δ; positivity
  let η := a/(D*512)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨J,hJ,h⟩ := hw δ hδ η hη
  refine ⟨δ,η,J,2*a,⟨hδ,hJ,by positivity,?_⟩,h⟩
  have h1 : G*(π*4/3*δ) = a := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  have h2 : D*512*η = a := mul_div_cancel₀ _ (by positivity)
  rw [h1,h2]
  unfold a
  linarith

theorem loss (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hw : Level f κ δ η J r)
    (hc : Margin l D ν₀ G ε δ η J ξ)
    (hr : 0 < r) (hd : 0 < ‖x-w‖) (hfar : J^2*r ≤ ‖x-w‖)
    (hs : s = J*r/‖x-w‖) (hu : 2*s ≤ 1)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x) :
    (∫ σ, ribbon b (incoming (x,w)) s σ *
      LocalMass.step (1+‖x‖) (CapMass.cap r) f x w σ ∂surface) ≤
      -(s^(-ν₀)*(ξ*r^κ)) := by
  have hj := zero_lt_one.trans_le hc.ratio
  have hs' : 0 < s := by rw [hs]; positivity
  have hδ := hc.cut
  have hi := gain hb hg hf (show 0 < δ*r^(κ-3) by positivity) hs' hu hd hr hc.ratio hs
    hfar (hw x (incoming (x,w)))
  have hh : s^(-ν₀)*(D*512/J^2)*(η*J^2*r^κ) = s^(-ν₀)*(D*512*η)*r^κ := by field_simp
  rw [scaled_volume hr,hh] at hi
  refine hi.trans ((sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (bandFloor_pos hb.lower_pos _).le
      (by positivity)))).trans ?_)
  have h := mul_le_mul_of_nonneg_left hc.budget (show 0 ≤ s^(-ν₀)*r^κ by positivity)
  linarith only [h]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
