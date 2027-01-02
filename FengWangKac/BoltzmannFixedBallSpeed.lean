import FengWangKac.BoltzmannFixedBallScale

/-! # Linear pressure dependence of the upper speed at a localized maximum -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

def charge (γ G H C ν : ℝ) :=
  1 + nearCharge γ G H 32 1024 + (2*512)^3 *
    |InteriorTrace.fee G 2 32 512 (C*1024) 1024 1024 ν|

theorem charge_pos (hγ : VerySoft γ) (hg : 1 ≤ G) (H C ν : ℝ) :
    0 < charge γ G H C ν := by
  have h := nearCharge_nn hγ hg H 32 1024
  unfold charge
  positivity

theorem speed_limit (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hk : 0 < κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀)) (hr : 0 < r)
    (hK : 1 ≤ K) (hm : Adaptive.Growth f κ (1024*K) r)
    (hx : Peak 3 (512*r) r y f x) (hs : Slope 3 C) (hH : Tilt 3 H)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * (shade 3 (512*r) y x * CapMass.motion b γ f x r) ≤
      charge γ G H C ν₀ * K * r^κ * (K + pressure f r κ y) := by
  have hz := shade_pos (show 0 < 512*r by positivity) 3 x y
  have hn := (hm.watch hr x 512).near hi hm.density hg hγ hH hr
    (by norm_num : (4:ℝ) ≤ 32) le_rfl (by norm_num) hx
  have h₁ : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have hn' := nearCharge_nn hγ hg.size H 32 1024
  have h₂ : shade 3 (512*r) y x * (r^ν₀ * CapMass.drift b γ f x r (localPairs x 32 r)) ≤
      nearCharge γ G H 32 1024 * K^2 * r^κ := by
    refine (mul_le_mul_of_nonneg_left ?_ hz.le).trans
      (mul_le_of_le_one_left (by positivity) (shade_le (by positivity) _ _ _))
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn)
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H 32 1024*K^2*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge;ring
      _ = _ := by rw [h₁,mul_one]
  let F := InteriorTrace.fee G 2 32 512 (C*1024) 1024 1024 ν₀
  have h₃ := Adaptive.upper_far hg hν hγ hk he hm hs hr le_rfl hx hi
  rw [show InteriorTrace.fee G 2 32 512 (C*(1024*K)) (1024*K) (1024*K) ν₀ = F*K by
    unfold F InteriorTrace.fee;ring] at h₃
  have h₄ := displaced hm.density hk hu hr hr (by norm_num : (1:ℝ) ≤ 512)
    (by linarith) le_rfl y x
  rw [shade_swap] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ |F| * K*r^κ)
  have h₆ := mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self F)
      (by positivity)) (by positivity)) (pressure_nn hm.density _ _ _))) hz.le
  have hv := pressure_nn hm.density r κ y
  have h₇ : nearCharge γ G H 32 1024 ≤ charge γ G H C ν₀ := by
    change nearCharge γ G H 32 1024 ≤ 1 + nearCharge γ G H 32 1024 + (2*512)^3 * |F|
    linarith only [abs_nonneg F]
  have h₈ : (2*512)^3*|F| ≤ charge γ G H C ν₀ :=
    le_add_of_nonneg_left (by linarith)
  rw [CapMass.split_motion hi 32,mul_left_comm,mul_add,mul_add]
  linarith only [h₂,h₅,h₆,mul_le_mul_of_nonneg_right h₇ (by positivity : 0 ≤ K^2*r^κ),
    mul_le_mul_of_nonneg_right h₈ (by positivity : 0 ≤ K*r^κ*pressure f r κ y)]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
