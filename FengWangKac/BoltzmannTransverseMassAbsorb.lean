import FengWangKac.BoltzmannTransverseMassEstimate
import FengWangKac.BoltzmannTransverseMassCost

/-! # Absorbing the local return into a fixed fraction of the angular loss -/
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

def factor (D M : ℝ) := 512 * D * M^4
def ratio (D M B j : ℝ) (n : ℕ) (l ν₀ : ℝ) :=
  (bandFloor l ν₀/4) / (factor D M * rate M B j n)

theorem factor_pos (hD : 0 < D) (hM : 1 ≤ M) : 0 < factor D M :=
  by unfold factor; positivity

theorem ratio_pos (hD : 0 < D) (hM : 1 ≤ M) (hB : 0 < B)
    (hj : 2 < j) (n : ℕ) (hl : 0 < l) (ν₀ : ℝ) :
    0 < ratio D M B j n l ν₀ := by
  have h₁ := bandFloor_pos hl ν₀
  have h₂ := factor_pos hD hM
  have h₃ := incidence_pos hM hB hj
  have hv := unitVol_pos
  unfold ratio rate
  positivity

theorem rate_mul (hD : 1 ≤ D) (hX : 1 ≤ X) (B j : ℝ) (n : ℕ) :
    rate (D*X) B j n ≤ X^2*rate D B j n := by
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (incidence_mul hD hX B j) (by positivity : (0:ℝ) ≤ 36 * 4^n)) unitVol_pos.le) (le_of_eq ?_)
  unfold rate
  ring

theorem absorb (hX : 1 ≤ X) (hK : 1 ≤ K) (hD : 0 < D) (hM : 1 ≤ M) (hB : 0 < B)
    (hj : 2 < j) (hl : 0 < l) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (h : s = ratio D M B j n l ν₀) :
    factor D M/(X*K)^2 * (E/(s*K/X) + s*K/X * rate (M*X) B j n * (X*K) * Z) ≤
      factor D M / s / K^3 * E + bandFloor l ν₀/4 * Z := by
  have hs : 0 < s := by rw [h]; exact ratio_pos hD hM hB hj n hl ν₀
  have hf := factor_pos hD hM
  have hi := incidence_pos hM hB hj
  have hv := unitVol_pos
  have ht : s * (factor D M * rate M B j n) = bandFloor l ν₀/4 := by
    rw [h,ratio,div_mul_cancel₀ _ (show factor D M * rate M B j n ≠ 0 by unfold rate; positivity)]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (div_le_self
      (show 0 ≤ factor D M/s/K^3*E by positivity) hX)
    field_simp
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rate_mul hM hX B j n) (by positivity : 0 ≤ s*K/X))
      (by positivity : 0 ≤ X*K)) hZ) (by positivity)) (le_of_eq ?_)
  rw [← ht]
  field_simp

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
