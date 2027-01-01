import FengWangKac.BoltzmannSpatialMomentKernel
import FengWangKac.BoltzmannHSEpFloor

/-! # A comparison cost controlled by quadratic ball growth -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}

def radial (K : ℝ) := 1 + CapMass.budget K 2 1

theorem radial_pos (hK : 1 ≤ K) : 0 < radial K :=
  add_pos one_pos (CapMass.budget_pos hK (by norm_num))

theorem spin (hf : Density f) (hγ : VerySoft γ) (hg : CapMass.Growth f 0 K 2)
    (hK : 1 ≤ K) (v : Velocity) :
    Expected (spinLaw γ) (fun x => x.1^2 * f (partner v x)) (radial K) := by
  have hi := SpatialMoment.inverse_bound hf hg hK (show (0:ℝ) < 1 by norm_num)
    (by norm_num) v
  have hp : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,
      by rw [integral_sub_left_eq_self]; exact hf.mass.le⟩
  have hq : Expected volume (fun z => Interior.kernel f v 1 (v-z)) (CapMass.budget K 2 1) :=
    ⟨(integrable_comp_sub_left _ v).mpr hi.integrable,
      by rw [integral_sub_left_eq_self]; exact hi.le⟩
  have hu : Expected (powerLaw γ) (fun z => ‖z‖^2*f (v-z)) (radial K) := by
    rw [powerLaw_expected]
    refine (hp.add hq).mono (by have := hf.measurable; fun_prop)
      (fun z => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf.nonneg _))) ?_
    intro z
    have h : ‖z‖^γ * ‖z‖^2 ≤ 1+‖z‖^(-1:ℝ) := by
      rcases lt_or_ge ‖z‖ 1 with hz|hz
      · exact (Spread.pow_near hγ (norm_nonneg _) hz).trans (le_add_of_nonneg_left one_pos.le)
      rw [← Real.rpow_two,← Real.rpow_add (one_pos.trans_le hz)]
      exact (Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith [hγ.2])).trans
        (le_add_of_nonneg_right (by positivity))
    change ‖z‖^γ * (‖z‖^2*f (v-z)) ≤ f (v-z)+Interior.kernel f v 1 (v-z)
    rw [Interior.kernel,show v-z-v = -z by abel,norm_neg]
    linarith only [mul_le_mul_of_nonneg_right h (hf.nonneg (v-z))]
  simpa only [spoke_norm,sq_abs,partner] using
    spinLaw_expected γ 0 (by have := hf.measurable; fun_prop) hu

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
