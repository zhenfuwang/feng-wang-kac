import FengWangKac.BoltzmannTransversePeakSum

/-! # A return budget independent of the resolution of the angular grid -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def area (M : ℝ) := unitVol/(8*M)^2
def fare (M B j : ℝ) := incidenceCost M B j * (8*M)
def amplitude (M B j : ℝ) := area M / 8 / fare M B j
def threshold (M B j : ℝ) := amplitude M B j * area M / 8

theorem area_pos (hM : 1 ≤ M) : 0 < area M := div_pos unitVol_pos (by positivity)
theorem fare_pos (hM : 1 ≤ M) (hB : 0 < B) (hj : 2 < j) : 0 < fare M B j :=
  mul_pos (incidence_pos hM hB hj) (by positivity)
theorem amplitude_pos (hM : 1 ≤ M) (hB : 0 < B) (hj : 2 < j) : 0 < amplitude M B j :=
  div_pos (div_pos (area_pos hM) (by norm_num)) (fare_pos hM hB hj)
theorem threshold_pos (hM : 1 ≤ M) (hB : 0 < B) (hj : 2 < j) : 0 < threshold M B j :=
  div_pos (mul_pos (amplitude_pos hM hB hj) (area_pos hM)) (by norm_num)

theorem budget (hX : 1 ≤ X) (hM : 1 ≤ M) (hB : 0 < B) (hj : 2 < j)
    (hr : 0 < r) (ha : 0 < a) (hF : 0 < F) (hW : X^3 * W ≤ threshold M B j * F*r^3)
    (hs : s = amplitude M B j * r / (X^3*a)) :
    W + s^2 * F * (incidenceCost (M*X) B j * region M X r * a^2) ≤
      2*s * (area M * r^2 * a * (F/8)) := by
  have ht := amplitude_pos hM hB hj
  have hv := fare_pos hM hB hj
  have h₁ : s * (X^3*a) = amplitude M B j*r := by
    rw [hs,div_mul_cancel₀ _ (by positivity)]
  have h₂ : amplitude M B j * fare M B j = area M / 8 := div_mul_cancel₀ _ hv.ne'
  have h₃ : incidenceCost (M*X) B j * region M X r ≤ fare M B j * X^3*r := by
    refine le_trans (mul_le_mul_of_nonneg_right (incidence_mul hM hX B j)
      (by unfold region; positivity : 0 ≤ region M X r)) (le_of_eq ?_)
    unfold region fare
    ring
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg a)) (show 0 ≤ s^2 * F by positivity)
  have h₅ : 0 < s := by rw [hs]; positivity
  have h₆ : W ≤ s * (area M * r^2 * a * (F/8)) := by
    apply (mul_le_mul_iff_right₀ (show 0 < X^3 by positivity)).mp
    refine hW.trans_eq ?_
    unfold threshold
    linarith only [congrArg (fun y => y * area M * F * r^2) h₁]
  have h₇ : s * (X^3*a) * fare M B j = area M/8*r := by
    rw [h₁,mul_right_comm,h₂]
  have h₈ : s^2 * F * (fare M B j * X^3*r*a^2) = s * (area M * r^2 * a * (F/8)) := by
    linarith only [congrArg (fun y => y * s * F * r * a) h₇]
  linarith only [h₄,h₆,h₈]

theorem area_eq (hM : 1 ≤ M) (r : ℝ) (hn : (0:ℝ) < n) :
    area M * r^2 * mesh M r n = unitVol * (mesh M r n)^3 * (n:ℝ)^2 := by
  unfold area mesh
  field_simp

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
