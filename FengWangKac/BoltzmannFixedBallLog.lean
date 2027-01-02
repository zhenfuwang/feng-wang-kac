import FengWangKac.BoltzmannFixedBallScale

/-! # Critical pressure costs at most one logarithm above the observation scale -/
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

def width (r : ℝ) := 1 + |Real.log r|/Real.log 2

theorem width_one (r : ℝ) : 1 ≤ width r := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  exact le_add_of_nonneg_right (by positivity : 0 ≤ |Real.log r|/Real.log 2)

theorem double (hr : 0 < r) (hu : 2*r ≤ 1) : width r = width (2*r)+1 := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold width
  rw [abs_of_nonpos (Real.log_nonpos hr.le (by linarith : r ≤ 1)),
    abs_of_nonpos (Real.log_nonpos (by positivity) hu),Real.log_mul (by norm_num) hr.ne']
  field_simp
  ring

theorem logarithm (hk : 0 < κ) (hu : κ ≤ 3) (x : Velocity) :
    ∀ r ∈ Ioc (0:ℝ) 1, Adaptive.Growth f κ K r →
      pressure f r κ x ≤ 128*K*width r := by
  refine LogMorrey.descend 1 ?_
  intro r hr ih hm
  have hr' := hr.1
  have hK := hm.pos
  rcases le_total 1 (2*r) with h|h
  · refine (Landing.pressure_bound hm.density hk (by norm_num : (0:ℝ) < 1/2)
      (by linarith : 1/2 ≤ r) x).trans ?_
    rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv]
    have h₁ : (2:ℝ)^κ ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu).trans_eq (by norm_num)
    linarith only [h₁,one_le_mul_of_one_le_of_one_le hm.bound (width_one r)]
  have hi := ih _ (left_mem_Icc.mpr h) (hm.above (by linarith : r ≤ 2*r))
  have h₁ : (4:ℝ)^κ ≤ 64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu).trans_eq (by norm_num)
  rw [double hr' h]
  linarith only [hi,increment hm hk hr' x,mul_le_mul_of_nonneg_left h₁ hK.le]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
