import FengWangKac.BoltzmannTiltRateSplit

/-! # Vanishing angular second moment of the removed cap -/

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

def lostWeight (b : Angular) (ε x : ℝ) :=
  (b x - truncatedAngle b ε x) * (arccos x)^2

def lostMoment (b : Angular) (ε : ℝ) :=
  ∫ σ, lostWeight b ε (dot pole σ) ∂surface

theorem lostWeight_nonneg (b : Angular) (ε x : ℝ) : 0 ≤ lostWeight b ε x :=
  mul_nonneg (sub_nonneg.mpr (truncatedAngle_le _ _ _)) (sq_nonneg _)

theorem lostWeight_le (b : Angular) (ε x : ℝ) :
    ‖lostWeight b ε x‖ ≤ powerWeight b 2 x := by
  rw [Real.norm_of_nonneg (lostWeight_nonneg _ _ _),powerWeight,rpow_two]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (truncatedAngle_nonneg _ _ _)) (sq_nonneg _)

theorem lost_meas (b : Angular) (ε : ℝ) (e : Direction) :
    Measurable (fun σ => lostWeight b ε (dot e σ)) :=
  ((b.measurable.sub (truncatedAngle_measurable b ε)).comp (measurable_dot e)).mul
    ((measurable_arccos.comp (measurable_dot e)).pow_const (2:ℕ))

theorem lost_integrable (hb : PowerAngles b₀ β ν₀ θ c C) (ε : ℝ) (e : Direction) :
    Integrable (fun σ => lostWeight b₀ ε (dot e σ)) surface :=
  (hb.power_integrable hb.exponent.2 e).mono' (lost_meas _ _ _).aestronglyMeasurable
    (ae_of_all _ fun _ => lostWeight_le _ _ _)

theorem lost_eq (b : Angular) (ε : ℝ) (e : Direction) :
    (∫ σ, lostWeight b ε (dot e σ) ∂surface) = lostMoment b ε :=
  angular_integral _ _ _

theorem lost_limit (hb : PowerAngles b₀ β ν₀ θ c C) :
    Tendsto (lostMoment b₀) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : Direction, (0:ℝ) ∂surface := by simp
  conv_rhs => arg 1; rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun σ => powerWeight b₀ 2 (dot pole σ)) ?_ ?_
    (hb.power_integrable hb.exponent.2 pole) ?_
  · exact Eventually.of_forall fun _ => (lost_meas _ _ _).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => lostWeight_le _ _ _
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_angle hb.folded (dot pole σ)] with ε h
  simp only [lostWeight,h,sub_self,zero_mul]

def lostFrequency (b : Angular) (ε : ℝ) :=
  16*ε*angleMoment b 2 + 4*lostMoment b ε

theorem lostFrequency_limit (hb : PowerAngles b₀ β ν₀ θ c C) :
    Tendsto (lostFrequency b₀) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun ε => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero,zero_mul,add_zero] using
    ((h.const_mul 16).mul_const (angleMoment b₀ 2)).add ((lost_limit hb).const_mul 4)

end Tilt

end Matching

end FengWangKac.Boltzmann
