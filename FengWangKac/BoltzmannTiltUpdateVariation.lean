import FengWangKac.BoltzmannTiltCoupledIntegral

/-! # Logarithmic Lipschitz continuity of a collision update on pair energy balls -/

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

def updateFactor (L : ℝ) := 96+11*L + diagonalFactor L

theorem updateFactor_pos (hl : 0 ≤ L) : 0 < updateFactor L := by
  unfold updateFactor diagonalFactor
  positivity

theorem absorb_frequency {H₀ : ℝ} (hw : Clock W B) (hf : PositiveDensity f) (hh : 1 ≤ H₀)
    (h₁ : (∫ σ, W (p₁,σ) * gainRatio f (p₁,σ) ∂surface) ≤
      H₀ * ((∫ σ, W (p₂,σ) * gainRatio f (p₂,σ) ∂surface) + D))
    (h₂ : W.pair.frequency p₂ ≤ H₀*(W.pair.frequency p₁ + D)) :
    B*updated W B f p₁ ≤ H₀ * (B*updated W B f p₂ + 2*D) := by
  rw [updated_gain hw hf,updated_gain hw hf] at h₁
  have he : W.pair.frequency p₁ + W.pair.frequency p₂ ≤ B := by
    linarith only [hw.slack p₁,hw.slack p₂]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hh)]

theorem update_cushion (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : PositiveDensity f) (hR : 1 ≤ R) (hd : 0 ≤ d) (L : ℝ) (p : Pair) :
    let W := retained b₀ γ
    let B := rateClock b₀
    B*updated W B f p + 2*cushion b₀ L d ≤
      exp (diagonalFactor L*R*d) * (B*updated W B f p) := by
  intro W B
  have hw : Clock W B := retained_clock hb hγ
  have h₀ := angleMoment_nonneg b₀ 2
  have hs : 2*angleMoment b₀ 2 ≤ B*updated W B f p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (updated_lower hw hf p) hw.positive.le)
    unfold B rateClock speedup capFrequency
    linarith only [h₀]
  have hu : 0 ≤ B*updated W B f p := (by positivity : 0 ≤ 2*angleMoment b₀ 2).trans hs
  have hv : 0 ≤ diagonalFactor L*d := by unfold diagonalFactor; positivity
  have ht := (le_mul_of_one_le_left (by positivity : 0 ≤ 2*angleMoment b₀ 2) hR).trans
    (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hR))
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (diagonalFactor L*R*d)) hu
  unfold cushion
  linarith only [mul_le_mul_of_nonneg_left ht hv,he]

theorem update_variation (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (ht : Test f)
    (hR : 1 ≤ R) (hp : pairSize (x,y) ≤ R^2) (hq : pairSize (x,z) ≤ R^2) :
    updated (retained b₀ γ) (rateClock b₀) f (x,y) ≤ exp (updateFactor L*R*‖z-y‖) *
      updated (retained b₀ γ) (rateClock b₀) f (x,z) := by
  obtain ⟨h₁,h₂⟩ := coupled_integrals hb hγ hf ht hR hp hq
  have hw := retained_clock hb hγ
  have he := variationFactor_one hf.logControl.nonneg (zero_le_one.trans hR) (norm_nonneg (z-y))
  have hh := absorb_frequency (p₁ := (x,y)) (p₂ := (x,z)) hw hf.density he h₁ h₂
  have hu := update_cushion hb hγ hf.density hR (norm_nonneg (z-y)) L (x,z)
  refine le_of_mul_le_mul_left (hh.trans ((mul_le_mul_of_nonneg_left hu
    (zero_le_one.trans he)).trans_eq ?_)) hw.positive
  rw [show updateFactor L*R*‖z-y‖ = (96+11*L)*R*‖z-y‖ + diagonalFactor L*R*‖z-y‖ by
    unfold updateFactor; ring,exp_add]
  unfold variationFactor
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
