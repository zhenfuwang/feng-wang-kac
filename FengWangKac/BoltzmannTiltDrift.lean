import FengWangKac.BoltzmannTiltCarreMean
import FengWangKac.BoltzmannSectorDrift
import FengWangKac.BoltzmannEntropyLinear

/-! # Absorb the small collision drift of the matching correction at equilibrium -/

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

theorem sub_loss (hz : Combination W₀ W W' 1 1)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hu : W'.pair.Bounded D)
    (hs : Sector S R₀) (hx : SectorLaw S x₀) :
    entropyLoss W' x₀ ≤ entropyLoss W₀ x₀ := by
  have he : entropyLoss W₀ x₀ = entropyLoss W x₀ + entropyLoss W' x₀ := by
    simpa only [entropyLoss,one_mul] using hz.dissipation_eq
      (hx.thermal_terms hs hw (label₀ hn)) (hx.thermal_terms hs hu (label₀ hn))
  rw [he]
  exact le_add_of_nonneg_left (hx.loss_nonneg hs hn hw)

theorem Approx.small_drift (h : Approx W L f Q T K) (hz : Combination W₀ W W' 1 1)
    (hn : 2 ≤ n) (hu : W'.pair.Bounded D) (hS : Sector S R₀) (hx : SectorLaw S x₀)
    (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hc : 0 ≤ C) (hm : SmallMotion Q C)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hw : ∀ z, W' z ≤ full b₀ γ z) (hs : SmallChanges W')
    (hF : EntropyPair x₀ (tensorDensity f))
    (hh : (∫ X, entropyDensity x₀ (tensorDensity f) X) ≤ n*d)
    (ht : τ ≤ d) (hp : 0 < s) :
    -((n:ℝ)⁻¹ * expectation x₀ (master W' (correction Q τ))) ≤
      entropyLoss W₀ x₀ / s + s * (variationRate K C b₀ * (1+2*exp 2) * d) := by
  have hv := h.correction_test n hτ.1
  obtain ⟨B,hB⟩ := hv.bound
  have hd := drift_cost hn hu hx.integrable hx.nonneg hv.meas.aestronglyMeasurable
    (B := B) (fun V => (Real.norm_eq_abs _).trans_le (hB V)) baseThermal_equilibrium
    baseThermal_density (hx.thermal_terms hS hu (label₀ hn)) (-s)
  have he := h.correction_small hn hτ hc hm hγ hb hw hs hu hF hh ht
  have hj := hd.trans (add_le_add (sub_loss hz hn h.clock.bounded hu hS hx)
    (mul_le_mul_of_nonneg_left he (sq_nonneg (-s))))
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add s (entropyLoss W₀ x₀ / s),mul_div_cancel₀ _ hp.ne']
  linarith only [hj]

end Tilt

end Matching

end FengWangKac.Boltzmann
