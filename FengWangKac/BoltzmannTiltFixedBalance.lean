import FengWangKac.BoltzmannTiltMovingBalance
import FengWangKac.BoltzmannLogControl
import FengWangKac.BoltzmannEntropyBalance

/-! # Entropy against the initial product as an integral of the uncorrected flux -/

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

theorem stationary_reference (hf : LogSlice f c C a A L₀) (ht : 0 ≤ t) (R : ℝ) :
    TimeReference (fun _ => f) (fun _ _ => 0) 0 t R (gaussianFloor c A R)
      (max C (gaussianFloor c A R)) := by
  have hp := hf.bounds.floor_pos R
  refine ⟨ht,hp,le_max_right _ _,fun _ _ => hf.density,
    hf.continuous.measurable.comp measurable_snd,measurable_const,
    fun _ _ v hv => ⟨hf.bounds.local_floor hv,
      (hf.bounds.upper_const v).trans (le_max_left _ _)⟩,?_,?_⟩
  · intro _ _ _ _
    rw [abs_zero]
    exact hp.le.trans (le_max_right _ _)
  exact Eventually.of_forall fun _ _ _ _ => by simp

theorem fixed_rate (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) (k : Fin n) :
    entropyRate W F f (fun v => 0 / f v) k = (n:ℝ)⁻¹ * flux W F f := by
  simp only [entropyRate,production,zero_div,sub_zero,sub_add_cancel,flux,normalization,mul_assoc]

theorem fixed_balance (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) (hf : LogSlice f c C a A L₀) (ht : 0 ≤ t) :
    let Y := fun u => (particleForm hn hw).flow u x₀
    let J := fun u => (n:ℝ)⁻¹ * flux W (Y u) f
    IntervalIntegrable J volume 0 t ∧
      (∫ u in (0:ℝ)..t, J u) = normalizedEntropy (Y t) (tensorDensity f) -
        normalizedEntropy x₀ (tensorDensity f) := by
  obtain ⟨_,_,hd⟩ := hx.band
  simpa only [fixed_rate,Form.flow_zero] using hs.entropy_balance hn hw
    (stationary_reference hf ht R) hd hx.symmetric le_rfl (label₀ hn) le_rfl ht le_rfl

end Tilt

end Matching

end FengWangKac.Boltzmann
