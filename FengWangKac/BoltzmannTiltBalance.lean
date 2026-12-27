import FengWangKac.BoltzmannTiltChangeBalance
import FengWangKac.BoltzmannTiltDifferential

/-! # Exact relative entropy evolution against the unnormalized matching density -/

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

theorem Law.comparison_balance (h : Law f Q)
    (hs : Sector S R) (hx : SectorLaw S x₀) (hf : LogSlice f c C a A L₀)
    (hn : 2 ≤ n) (hu : W.pair.Bounded D) (hw : Window n L t) :
    let Y := fun u => (particleForm hn hu).flow u x₀
    let J := fun u => instantaneous W (Y u) f Q L (speed n L*u)
    let Z := Tilt.density f Q (speed n L*t)
    Integrable (entropyDensity (Y t) Z) ∧ IntervalIntegrable J volume 0 t ∧
      (∫ u in (0:ℝ)..t, J u) = normalizedEntropy (Y t) Z -
        normalizedEntropy x₀ (tensorDensity f) := by
  intro Y J Z
  have hx' := hx.flow hs hn hu hw.time
  obtain ⟨hi,he⟩ := h.corrected_entropy (hw.lt (right_mem_Icc.mpr hw.time))
    (hx'.entropy hs hf.density hf.bounds)
  obtain ⟨hf₁,hf₂⟩ := fixed_balance hs hx hn hu hf hw.time
  obtain ⟨hc₁,hc₂⟩ := h.change_balance hs hx hn hu hw
  have hj : J = fun u => (n:ℝ)⁻¹ * flux W (Y u) f -
      (n:ℝ)⁻¹ * changeRate W (Y u) Q L (speed n L*u) := by
    funext u
    unfold J instantaneous changeRate
    ring
  rw [hj]
  refine ⟨hi,hf₁.sub (hc₁.const_mul _),?_⟩
  rw [intervalIntegral.integral_sub hf₁ (hc₁.const_mul _),
    hf₂,intervalIntegral.integral_const_mul,hc₂]
  rw [show normalizedEntropy (Y t) Z = _ from he]
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
