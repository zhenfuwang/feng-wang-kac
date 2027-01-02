import FengWangKac.BoltzmannLandingFocus
import FengWangKac.BoltzmannLandingMargins

/-! # Controlling the close collisions and the coarse arrival integral together -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem near_payment (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (he : κ = -(γ+ν₀)) (hν : ν₀ < 1) (hm : Mass f κ K) (hr : 0 < r)
    (hj : 1 ≤ J) (hi : Integrable (test f x r) (full b γ).law)
    (hp : Position x y J r R) (hP : High γ G ν₀ κ K J A P) (hw : guard f y R ≤ M) :
    (J*r)^ν₀ * CapMass.drift b γ f x r (localPairs x (J^4) r) ≤ P/J^2 * M := by
  have hJ := zero_lt_one.trans_le hj
  have hu : r ≤ R := by linarith only [hp.width,mul_le_mul_of_nonneg_right hj hr.le,hr]
  have hR := hr.trans_le hu
  have h₀ := one_le_pow₀ (n := 4) hj
  have hh := enlarged hm.density hR hw (by linarith : 1 ≤ 17*J^4)
    (by linarith only [hp.center,hR,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ J^4),
      mul_le_mul_of_nonneg_right h₀ hR.le] : 16*J^4*r+‖x-y‖ ≤ 17*J^4*R)
  refine (near_bound hg hγ he hν hm hr hj hi).trans
    ((mul_le_mul_of_nonneg_left hh (near_nn hg.size hm.bound hν he hJ)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hP.price ((guard_nn hm.density hR y).trans hw)

theorem major_payment (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : Mass f κ K) (hr : 0 < r) (hj : 0 < J) (hA : 1 ≤ A) (hR : R = A*(J*r))
    (hP : High γ G ν₀ κ K J A P) (hu : pressure f R κ y ≤ B*P)
    (hw : guard f y R ≤ M) (hB : 1 ≤ B)
    (ht : Integrable (test f y R) (full b γ).law) (a : ℝ) (n : ℕ) (ha : 0 < a) (x : Velocity) :
    shade n a y x * ((J*r)^ν₀*factor l D ν₀ J * excess b γ G ν₀ κ K J r R f y) ≤
      (J*r)^ν₀*factor l D ν₀ J * CapMass.motion b γ f y R +
      response l D G ν₀ κ B * (P/J^2)*M := by
  have hA₀ := zero_lt_one.trans_le hA
  have hR₀ : 0 < R := by rw [hR]; positivity
  have hq := mul_pos hj hr
  have hq' : J*r ≤ R := by rw [hR]; exact le_mul_of_one_le_left hq.le hA
  have hF := factor_pos hb.lower_pos hb.upper_pos hj ν₀
  have hh : 0 ≤ excess b γ G ν₀ κ K J r R f y :=
    (integral_nonneg (bill_nonneg hg hγ hk he hR₀ hq hq' hm.density y)).trans
      (bill_expected hg hγ hk he hν hR₀ hq hm ht).le
  refine (mul_le_of_le_one_left (by positivity) (shade_le ha n x y)).trans ?_
  rw [excess,mul_add,← mul_assoc _ _ (mass f y R)]
  have hG := hg.size
  have hp := hP.pos
  have hc := cost_pos hb.lower_pos hb.upper_pos ν₀
  refine add_le_add le_rfl (mul_le_mul (response_bound hb.lower_pos hb.upper_pos hg.size
    hj hr hA₀ hR hP hu) (inner_mass hm.density hR₀ hw) (mass_nn hm.density _ _) ?_)
  unfold response
  positivity

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
