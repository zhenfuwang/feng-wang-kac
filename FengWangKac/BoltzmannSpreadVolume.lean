import FengWangKac.BoltzmannSpreadBarrier
import FengWangKac.BoltzmannOutwardBall

/-! # Recovering ordinary velocity volume in the weighted collision frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

open Metric

def weight (γ : ℝ) (x : Spin) := |x.1| ^ (-γ)

theorem weight_nonneg (γ : ℝ) (x : Spin) : 0 ≤ weight γ x :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem compensate (γ s : ℝ) (hf : Measurable f) (hi : Integrable f) :
    Integrable (fun x => weight γ x * f (spoke x s)) (spinLaw γ) ∧
    (∫ x, weight γ x * f (spoke x s) ∂spinLaw γ) = ∫ z, f z := by
  let F := fun z : Velocity => ‖z‖ ^ (-γ) * f z
  have hF : Measurable F := by unfold F; fun_prop
  have he : (fun z : Velocity => ‖z‖ ^ γ * F z) =ᵐ[volume] f := by
    have hz : ∀ᵐ z : Velocity ∂volume, z ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with z hz
    simp only [F,← mul_assoc,← Real.rpow_add (norm_pos_iff.mpr hz),add_neg_cancel,
      Real.rpow_zero,one_mul]
  have hj : Expected (powerLaw γ) F (∫ z, f z) :=
    powerLaw_expected.mpr ⟨hi.congr he.symm,(integral_congr_ae he).le⟩
  have hm : Measurable (fun z : Velocity => ENNReal.ofReal (‖z‖ ^ γ)) := by fun_prop
  have ht : ∀ᵐ z : Velocity ∂volume, ENNReal.ofReal (‖z‖ ^ γ) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hs : (∫ x, F (spoke x s) ∂spinLaw γ) = ∫ z, f z := by
    rw [integral_preserving (spinLaw_preserving γ s) hF.aestronglyMeasurable,
      powerLaw,integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),smul_eq_mul]
    exact integral_congr_ae he
  simpa only [F,spoke_norm,weight] using
    And.intro (spinLaw_expected γ s hF hj).integrable hs

def window (γ : ℝ) (v : Velocity) (r : ℝ) (x : Spin) :=
  weight γ x * (closedBall v r).indicator (fun _ => (1:ℝ)) (spoke x 0)

theorem window_integral (γ : ℝ) (v : Velocity) (hr : 0 ≤ r) :
    Integrable (window γ v r) (spinLaw γ) ∧
    (∫ x, window γ v r x ∂spinLaw γ) = (π*4/3)*r^3 := by
  have hm : MeasurableSet (closedBall v r) := measurableSet_closedBall
  have hi := compensate γ 0 (measurable_const.indicator hm)
    ((integrableOn_const (C := (1:ℝ)) (measure_closedBall_lt_top (μ := volume)).ne).integrable_indicator hm)
  rw [integral_indicator hm,setIntegral_const,volume_velocity_ball v hr,smul_eq_mul,mul_one] at hi
  exact hi

end Spread

end FengWangKac.Boltzmann
