import FengWangKac.BoltzmannTiltProfileGain
import FengWangKac.BoltzmannTiltRateSplit

/-! # Coupling the retained gain and the reverse frequency estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def cushion (b : Angular) (L d : ℝ) := diagonalFactor L*d*angleMoment b 2

theorem coupled_gain (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (b : Angular)
    (hR : 1 ≤ R) (hp : pairSize (x,y) ≤ R^2) (hq : pairSize (x,z) ≤ R^2)
    (hc : cosine (x,z) ω = cosine (x,y) σ)
    (h₁ : ‖(outgoing (x,z) ω).1 - (outgoing (x,y) σ).1‖ ≤ 5*‖z-y‖)
    (h₂ : ‖(outgoing (x,z) ω).2 - (outgoing (x,y) σ).2‖ ≤ 5*‖z-y‖) :
    retained b γ ((x,y),σ) * gainRatio f ((x,y),σ) ≤
      variationFactor L R ‖z-y‖ *
        (retained b γ ((x,z),ω) * gainRatio f ((x,z),ω) +
          diagonalFactor L * ‖z-y‖ * powerWeight b 2 (dot (incoming (x,y)) σ)) := by
  have hf' (p : Pair) (u : Direction) : 0 ≤ gainRatio f (p,u) :=
    (div_pos (product_pos hf.density _) (product_pos hf.density _)).le
  have h := weighted_profile hγ hR hf.logControl.nonneg (norm_nonneg _)
    (speed_nonneg _) (speed_nonneg _) (speed_gap x y z)
    (arccos_nonneg (cosine (x,y) σ)) (arccos_le_pi _) (hf' _ _) (hf' _ _)
    (gain_near hf hR hp hq h₁ h₂) (fun h => gain_tiny hf hR hp h σ) (fun h => gain_tiny hf hR hq h ω)
  rw [retained_eq,retained_eq,hc,powerWeight,rpow_two]
  have hi := mul_le_mul_of_nonneg_right h (b.nonneg (cosine (x,y) σ))
  unfold cosine at hi
  unfold cosine dot
  linarith only [hi]

theorem coupled_frequency (hγ : VerySoft γ) (b : Angular) (hl : 0 ≤ L)
    (hR : 1 ≤ R) (hc : cosine (x,z) ω = cosine (x,y) σ) :
    retained b γ ((x,z),ω) ≤ variationFactor L R ‖z-y‖ *
      (retained b γ ((x,y),σ) + diagonalFactor L * ‖z-y‖ *
        powerWeight b 2 (dot (incoming (x,y)) σ)) := by
  have he : (1:ℝ) ≤ exp (2*L) := one_le_exp_iff.mpr (by positivity)
  have hr := zero_le_one.trans hR
  have hv := speed_gap x y z
  rw [abs_sub_comm] at hv
  have h := weighted_profile hγ hR hl (norm_nonneg _) (speed_nonneg _) (speed_nonneg _) hv
    (arccos_nonneg (cosine (x,y) σ)) (arccos_le_pi _) zero_le_one zero_le_one
    (by rw [mul_one]; exact one_le_exp_iff.mpr (by positivity)) (fun _ => he) (fun _ => he)
  rw [retained_eq,retained_eq,hc,powerWeight,rpow_two]
  have hi := mul_le_mul_of_nonneg_right h (b.nonneg (cosine (x,y) σ))
  unfold cosine at hi
  unfold cosine dot
  linarith only [hi]

end Tilt

end Matching

end FengWangKac.Boltzmann
