import FengWangKac.BoltzmannTiltHighFlux
import FengWangKac.BoltzmannPortionMoment

/-! # Uniform control of the initial soft moment after energy conditioning -/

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

theorem low_moment (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hn : 2 ≤ n) :
    momentAverage γ (hf.datum.low n) ≤ 2*shortMomentBound C a := by
  let S := lowEnergy (tailLevel C a) n
  let G := fun V : Configuration n => tensorDensity f V * sampleMean (softMoment γ) V
  obtain ⟨hj,hg⟩ := hf.initial_moment hγ
  obtain ⟨hi,he⟩ := tensor_sampleMean hf.density (show 0 < n by omega) hj
  have hh : 0 ≤ G := by
    intro V
    exact mul_nonneg (tensorDensity_pos hf.density.pos V).le
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => (softMoment_pos γ (V i)).le)))
  have hu : ∀ᵐ V ∂volume, hf.datum.low n V * sampleMean (softMoment γ) V =
      (retained S (tensorDensity f))⁻¹ * S.indicator G V := by
    filter_upwards [hf.datum.portion_ae (tailLevel C a) n] with V hv
    change hf.datum.portion (tailLevel C a) n V * _ = _
    rw [hv,conditioned,mul_assoc]
    by_cases hV : V ∈ S <;> simp [S] at hV <;> simp [S,G,hV]
  have hm := (lowEnergy_sector (tailLevel C a) n).measurable
  have ht : retained S (tensorDensity f) > 0 := hf.datum.retained_pos hn
  have hb : (retained S (tensorDensity f))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ ht]
    linarith only [show 1/2 ≤ retained S (tensorDensity f) from hf.datum.retained_half hn]
  rw [momentAverage,expectation,integral_congr_ae hu,integral_const_mul]
  have hm' : (∫ V, S.indicator G V) ≤ shortMomentBound C a :=
    (integral_mono (hi.indicator hm) hi (Set.indicator_le_self' (fun V _ => hh V))).trans
      (he.trans_le hg)
  exact mul_le_mul hb hm' (integral_nonneg (fun _ => indicator_nonneg (fun V _ => hh V) _))
    two_pos.le

end Tilt

end Matching

end FengWangKac.Boltzmann
