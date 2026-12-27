import FengWangKac.BoltzmannPacketFiber

/-! # Reducing the product probability of the matching tube to two one-body bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}

theorem tube_measure [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hr : 100 ≤ R) (hB : 0 ≤ B)
    (hs : ∀ z ∈ zone R, ν.real (Metric.closedBall z (144/R)) ≤ B) :
    (μ.prod ν).real (tube R 6) ≤ B * μ.real (zone R) := by
  have hu : (μ.prod ν) (tube R 6) ≤ ENNReal.ofReal B * μ (zone R) := by
    rw [Measure.prod_apply (tube_open _ _).measurableSet]
    refine le_trans (b := ∫⁻ v, (zone R).indicator (fun _ => ENNReal.ofReal B) v ∂μ) ?_ ?_
    · refine lintegral_mono fun v => ?_
      by_cases he : (Prod.mk v ⁻¹' tube R 6).Nonempty
      · obtain ⟨z,hz⟩ := he
        rw [Set.indicator_of_mem (tube_zone hr hz)]
        have hx := hs z (tube_zone hr (tube_symmetric R 6 v z hz))
        refine le_trans (measure_mono fun w hw => tube_diameter hr hw hz) ?_
        simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal hx
      rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
      exact zero_le _
    rw [lintegral_indicator (zone_meas _),setLIntegral_const]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hu
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at h

structure Concentration (μ : Measure Velocity) (R r C : ℝ) : Prop where
  total : μ.real (zone R) ≤ C*r
  ball : ∀ z ∈ zone R, μ.real (Metric.closedBall z (144/R)) ≤ C*r / R^6

theorem Concentration.product [IsFiniteMeasure μ] (hc : Concentration μ R r C)
    (hr : 100 ≤ R) (hD : C^2 ≤ D) :
    (μ.prod μ).real (tube R 6) ≤ D * r^2 / R^6 := by
  have h := measureReal_nonneg.trans hc.total
  have hp : 0 ≤ C*r / R^6 := by positivity
  refine (tube_measure hr hp hc.ball).trans ?_
  refine (mul_le_mul_of_nonneg_left hc.total hp).trans ?_
  rw [div_mul_eq_mul_div,← sq,mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) (by positivity)

end Packets

end FengWangKac.Boltzmann
