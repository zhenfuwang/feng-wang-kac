import FengWangKac.BoltzmannDiffusePatch
import FengWangKac.BoltzmannLongBalance
import FengWangKac.BoltzmannLongInvariants

/-! # A positive integrable control of high velocities and high densities -/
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
namespace Diffuse
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

def expense (f : Velocity → ℝ) (v : Velocity) :=
  log (f v)*f v + 2*(‖v‖^2*f v) + exp (-1 * ‖v‖^2)

def total (H J : ℝ) :=
  H + 2*J + ∫ v : Velocity, exp (-1 * ‖v‖^2)

theorem expense_lower (hf : 0 < f v) :
    ‖v‖^2*f v ≤ expense f v ∧ log (f v)*f v ≤ expense f v := by
  have hp := exp_pos (-1 * ‖v‖^2)
  have hg := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hp hf)) hf.le
  rw [Real.log_div hp.ne' hf.ne',Real.log_exp,sub_mul _ 1,div_mul_cancel₀ _ hf.ne'] at hg
  unfold expense
  constructor
  · linarith only [hg,hf]
  · linarith only [hp,mul_nonneg (sq_nonneg ‖v‖) hf.le]

theorem expense_bound (hf : LogSlice f c C a A L) (hh : boltzmannEntropy f ≤ H)
    (hj : (∫ v, ‖v‖^2*f v) ≤ J) :
    Expected volume (expense f) (total H J) := by
  have hi := LongTime.entropy_integrable hf
  have he := LongTime.energy_int hf.density hf.bounds
  have hg := gaussian_integrable_velocity (a := 1) zero_lt_one
  have hm : Integrable (fun v => log (f v)*f v + 2*(‖v‖^2*f v)) :=
    hi.add (he.const_mul 2)
  refine ⟨hm.add hg,?_⟩
  unfold expense total
  rw [integral_add hm hg,integral_add hi (he.const_mul 2),
    integral_const_mul]
  exact add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left hj zero_le_two)) le_rfl

theorem stopped (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc (0:ℝ) T) (hh : boltzmannEntropy (u 0) ≤ H)
    (hj : (∫ v, ‖v‖^2*u 0 v) ≤ J) :
    Expected volume (expense (u t)) (total H J) := by
  refine expense_bound (hu.slice _ ht) ?_ ((LongTime.moments hu hb hγ ht).energy.trans_le hj)
  have he := (LongTime.entropy_balance hu hb hγ ht).2
  rw [intervalIntegral.integral_of_le ht.1] at he
  have hp : 0 ≤ ∫ r in Ioc (0:ℝ) t, dissipationRate b γ (u r) :=
    setIntegral_nonneg measurableSet_Ioc fun r hr =>
      LongTime.rate_nonneg (hu.slice _ ⟨hr.1.le,hr.2.trans ht.2⟩).density b γ
  linarith only [he,hp,hh]

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
