import FengWangKac.BoltzmannTiltTrialMotion
import FengWangKac.BoltzmannTiltRoundedBounds

/-! # Subpower growth of the spatial costs on logarithmic energy balls -/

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

namespace Subpower

variable {U V : ℕ → ℝ}

theorem motion_price (hu : Subpower U) (hv : Subpower V) :
    Subpower (fun n => motionPrice (U n) (V n)) := by
  have h₂ := constant (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := constant (zero_le_one : (0:ℝ) ≤ 1)
  have hh := h₁.add (h₂.mul hu)
  have hp := (hu.mul hh).add hu
  have hq := ((hv.mul (hh.pow 2)).add ((h₂.mul (hu.pow 2)).mul hh)).add hv
  exact ((hu.add (h₂.mul hv)).add hp).add (h₂.mul hq)

theorem slope_first (ha : 0 < a) (hk : 0 ≤ K) :
    Subpower (fun n => firstFactor (K*logRadius a n)) := by
  have hh := ((constant hk).mul (radius ha)).mul (radius_exp ha (2*K))
  simpa only [firstFactor,mul_assoc] using hh

theorem slope_mixed (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ C) :
    Subpower (fun n => mixedFactor (K*logRadius a n) C) := by
  have ht := capMass_nonneg
  have hh := ((constant (by positivity : 0 ≤ 2*capMass*C)).mul
    (slope_first ha hk)).mul (radius_exp ha (4*K))
  simpa only [mixedFactor,mul_assoc] using hh

theorem motion_slope (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ C) :
    Subpower (fun n => motionPrice (firstFactor (K*logRadius a n))
      (mixedFactor (K*logRadius a n) C)) :=
  (slope_first ha hk).motion_price (slope_mixed ha hk hc)

theorem entropy_cap (ha : 0 < a) (hb : 1 ≤ B) :
    Subpower (fun n => entropyCap B (logRadius a n)) := by
  have h₀ := zero_le_one.trans hb
  exact (constant (log_nonneg (le_add_of_nonneg_right (by positivity :
    (0:ℝ) ≤ 4*exp 1)))).add ((constant (by positivity : 0 ≤ 3*B)).mul ((radius ha).pow 2))

end Subpower

end Tilt

end Matching

end FengWangKac.Boltzmann
