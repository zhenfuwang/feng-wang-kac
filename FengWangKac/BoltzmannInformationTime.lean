import FengWangKac.BoltzmannInformationBound
import FengWangKac.BoltzmannLaplaceMoment

/-! # The uniform time integral of the truncated gain information -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

open Metric

theorem ball_linear_energy (hR : 1 ≤ R) :
    Expected (volume.restrict (closedBall (0 : Velocity) R)) linearEnergy
      (π * 8 / 3 * R^5) := by
  have hr := zero_le_one.trans hR
  have hm : Expected (volume.restrict (closedBall (0 : Velocity) R))
      (fun _ => 2*R^2) (π * 8 / 3 * R^5) := by
    refine ⟨integrableOn_const measure_closedBall_lt_top.ne,le_of_eq ?_⟩
    rw [setIntegral_const,smul_eq_mul,volume_velocity_ball _ hr]
    ring
  refine hm.mono_ae (by unfold linearEnergy; fun_prop)
    (ae_of_all _ fun v => zero_le_one.trans (linearEnergy_one v)) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
  have he := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hv) 2
  unfold linearEnergy
  nlinarith only [he,hR]

def informationCost (b : Angular) (γ L c C a A T : ℝ) :=
  localGainFactor γ L * gainTimeCost L c C a A b.betaTwo (largeFrequency b γ 1) T * (π*8/3)

namespace LogSolution

theorem frozen_slice (h : LogSolution b γ u T c C a A L) (t : ℝ) :
    LogSlice (freeze u T t) c C a A L :=
  h.slice _ ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩

theorem information_time (h : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) :
    Expected (volume.restrict (Ioc 0 T)) (fun t => informationBound b γ L R (freeze u T t))
      (informationCost b γ L c C a A T * R^8) := by
  have hf := h.initial
  have hp := gainTimeCost_nonneg hf.logControl.nonneg c hf.bounds.upper_pos.le hf.bounds.decay
    hf.bounds.exponent.le b.second_pos.le (largeRate_bounded hb hγ).nonneg h.time
  have hq := (ball_linear_energy hR).scale hp
  have hi := average_expected
    (f := fun t v => marginalRatio (largeRate b γ) (freeze u T t) v)
    (measurable_time_ratio _ h.curve.measurable)
    (fun t => marginalRatio_nonneg _ (h.frozen_slice t).density)
    (h.ratio_time hγ hb (fun _ => le_rfl)) hq
  refine (hi.scale (mul_nonneg (localGainFactor_pos γ L).le
    (pow_nonneg (zero_le_one.trans hR) 3))).trans (le_of_eq ?_)
  unfold informationCost
  ring

theorem gain_information_time (h : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) :
    Expected (volume.restrict (Ioc 0 T))
      (fun t => gainInformation (largeCut b γ ε) (freeze u T t) R)
      (informationCost b γ L c C a A T * R^8) :=
  (h.information_time hγ hb hR).mono
    ((measurable_time_quotient _ h.curve.measurable R).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
    (fun t => gainInformation_nonneg _ (h.frozen_slice t).density _)
    (fun t => (h.frozen_slice t).information_le hγ hb hR ε)

end LogSolution

theorem integrated_information (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D)
    (h : LogSolution b γ u T c C a A L) (hR : 1 ≤ R) (ε : ℝ) :
    IntervalIntegrable (fun t => gainInformation (largeCut b γ ε) (u t) R) volume 0 T ∧
    (∫ t in (0:ℝ)..T, gainInformation (largeCut b γ ε) (u t) R) ≤
      informationCost b γ L c C a A T * R^8 := by
  have hi := h.gain_information_time hγ hb hR ε
  have he : (fun t => gainInformation (largeCut b γ ε) (freeze u T t) R) =ᵐ[
      volume.restrict (Ioc 0 T)] fun t => gainInformation (largeCut b γ ε) (u t) R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [freeze_eq u (Ioc_subset_Icc_self ht)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.time,intervalIntegral.integral_of_le h.time]
  exact ⟨hi.integrable.congr he,(integral_congr_ae he.symm).le.trans hi.le⟩

end FengWangKac.Boltzmann
