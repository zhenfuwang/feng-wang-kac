import FengWangKac.BoltzmannTiltFluxSplit

/-! # A normalized differential inequality for the time dependent comparison -/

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

def instantaneous (W₀ : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (Q : Pair → ℝ) (L τ : ℝ) :=
  (n:ℝ)⁻¹ * (flux W₀ F f - expectation F (master W₀ (correction Q τ)) -
      speed n L * expectation F (growth Q τ))

def actionBudget (L B a K d s C d₀ : ℝ) (b : Angular) :=
  boundedPrice L B a * (1+K) * d + s * (variationRate K C b * (1+2*exp 2) * d₀)

theorem Approx.instantaneous_le (h : Approx W L f Q (tailError R B ε) K)
    (hz : Combination W₀ W W' 1 1) (hn : 2 ≤ n)
    (h₀ : W₀.pair.Bounded M₀) (hu : W'.pair.Bounded D) (hS : Sector S R₀) (hx : SectorLaw S x₀)
    (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hc : 0 ≤ C) (hm : SmallMotion Q C)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hw : ∀ z, W' z ≤ full b₀ γ z) (hs : SmallChanges W')
    (hg : TwoGaussians f c C₀ a A) (hF : EntropyPair x₀ (tensorDensity f))
    (hj : FiniteProduction W x₀ f k) (hj' : FiniteProduction W' x₀ f k)
    (hh : (∫ X, entropyDensity x₀ (tensorDensity f) X) ≤ n*d₀)
    (ht : τ ≤ d₀) (hp : 0 < s) (hB : 0 ≤ B)
    (hd : 1 ≤ n*d) (hd' : d₀ ≤ d) (he : ε ≤ d) (hr : tailBudget R C₀ a ≤ d) :
    instantaneous W₀ x₀ f Q L τ ≤ (n:ℝ)⁻¹ * flux W' x₀ f +
      entropyLoss W₀ x₀ / s + actionBudget L B a K d s C d₀ b₀ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := h.small_drift hz hn hu hS hx hτ hc hm hγ hb hw hs hF hh ht hp
  have hjump := h.bounded_collisions hg hn hτ hF hj hB hd
    (hh.trans (mul_le_mul_of_nonneg_left hd' hn'.le)) (ht.trans hd') he hr
  have hm₁ := mul_le_mul_of_nonneg_left hjump (inv_nonneg.mpr hn'.le)
  rw [← mul_assoc (n:ℝ)⁻¹ _ d, mul_comm (_ * (1+K)) (n:ℝ),
    inv_mul_cancel_left₀ hn'.ne'] at hm₁
  rw [instantaneous,flux_split hz hj hj',
    master_split hz h₀ h.clock.bounded hu hx.integrable (h.correction_test n hτ.1),
    actionBudget]
  linarith only [hm₁,ha]

end Tilt

end Matching

end FengWangKac.Boltzmann
