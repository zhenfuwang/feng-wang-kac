import FengWangKac.BoltzmannFixedBallTest
import FengWangKac.BoltzmannLocalFisherPhysicalUniform

/-! # Finding large square-root translation increments at the same stationary center -/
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

open Sharp.Sobolev Comparison.GradientChaos

def Detects (F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop) (κ : ℝ) :=
  ∃ B ≥ (1:ℝ), ∃ L > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ r > (0:ℝ), ∀ f,
    Adaptive.Growth f κ (1024*K) r → ∀ x,
    K*r^κ/4 < (∫ v in closedBall x (reach*r), f v) → F f x (B*r) (K/L)

def Gap (κ : ℝ) (f : Velocity → ℝ) (x : Velocity) (R A : ℝ) :=
  ∃ z : Velocity, ‖z‖ ≤ R ∧ A*R^κ < ∫ v in closedBall x R, squareGap f z v

def Energy (κ : ℝ) (f : Velocity → ℝ) (x : Velocity) (R A : ℝ) :=
  A*R^(κ-2) < ∫ v in closedBall x (4*R), field (canonical f) v

theorem detects (hu : κ < 3) : Detects (Gap κ) κ := by
  have hr₀ := one_pos.trans_le reach_big
  obtain ⟨J,hJ,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hu)).eventually
      (eventually_ge_atTop (16384*reach^κ)))).exists
  have hj : 0 < J := by linarith
  have hj' : 16384*(J*reach)^κ ≤ J^3 := by
    rw [Real.mul_rpow hj.le hr₀.le]
    rw [Real.rpow_sub hj,Real.rpow_ofNat,le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hb : 1 ≤ J*reach := one_le_mul_of_one_le_of_one_le (by linarith) reach_big
  refine ⟨J*reach,hb,16*(J*reach)^κ,by positivity,?_⟩
  intro K hK r hr f hm x hx
  obtain ⟨z,hz,hz'⟩ := (LocalFisher.alternative hm.density (mul_pos hr₀ hr) hJ
    (by positivity) hx).resolve_right (by
      rintro ⟨y,hy⟩
      rw [← mul_assoc J reach] at hy
      have hh := hy.trans_le (hm.ball _ (le_mul_of_one_le_left hr.le hb) y)
      rw [Real.mul_rpow (by positivity) hr.le] at hh
      linarith only [hh,mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ K*r^κ)])
  rw [← mul_assoc J reach] at hz hz'
  refine ⟨z,hz,?_⟩
  rw [Real.mul_rpow (by positivity) hr.le]
  refine lt_of_eq_of_lt ?_ hz'
  field_simp
  <;> ring

theorem energy (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < R)
    (h : Gap κ (u t) x R A) : Energy κ (u t) x R A := by
  obtain ⟨z,hz,hh⟩ := h
  have hp := physical_shift (hl.density _ ht) (hl.canonical_slice ht) hr hz x
  unfold Energy
  apply lt_of_mul_lt_mul_left _ (sq_nonneg R)
  rw [show R^2*(A*R^(κ-2)) = A*R^κ by rw [mul_left_comm,← Real.rpow_two,
    ← Real.rpow_add hr,show (2:ℝ)+(κ-2) = κ by ring]]
  exact hh.trans_le (hp.le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (integral_nonneg fun _ => sq_nonneg _)))

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
