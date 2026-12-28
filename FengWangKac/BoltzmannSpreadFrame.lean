import FengWangKac.BoltzmannSpreadBand

/-! # The angular frame identity for logarithmically controlled density slices -/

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

theorem impact_eq (hf : PositiveDensity f) (v w : Velocity) (σ : Direction) :
    impact f v (w,σ) = densityIncrement f (v,w) σ := by
  rw [densityIncrement,mul_comm,reflectedGain_eq hf]
  rfl

theorem flux_bound (h : LogSlice f c C a A L) (hb : b.Folded)
    (γ : ℝ) (v w : Velocity) (σ : Direction) :
    ‖partnerRate b γ v (w,σ)*impact f v (w,σ)‖ ≤
      collisionScale L C a * weightedRadial (a/2) γ v w *
        secondWeight b (dot (Boltzmann.incoming (v,w)) σ) := by
  rw [impact_eq h.density,weightedRadial,← mul_assoc]
  exact h.density_angular hb (W := full b γ) (fun _ => le_rfl) _ _

theorem impact_int (h : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun p => partnerRate b γ v p * impact f v p) (volume.prod surface) := by
  have hm := ((measurable_partnerRate b γ v).mul (impact_meas h.continuous v))
  have hi (w : Velocity) :
      Integrable (fun σ => partnerRate b γ v (w,σ) * impact f v (w,σ)) surface := by
    simp_rw [impact_eq h.density]
    change Integrable (fun σ => full b γ ((v,w),σ) * densityIncrement f (v,w) σ) surface
    exact h.density_integrable hb (W := full b γ) (fun _ => le_rfl) (v,w)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi,?_⟩
  have hu := weightedRadial_mean (half_pos h.bounds.decay) hγ v
  refine (hu.integrable.const_mul (collisionScale L C a*b.betaTwo)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono (hi w).norm
    ((b.second_integrable (Boltzmann.incoming (v,w))).const_mul _)
    (flux_bound h hb γ v w)).trans_eq ?_
  rw [integral_const_mul,b.second_integral]
  ring

theorem log_frame (h : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Integrable (Decay.angularDrift γ f v) (angleMeasure b) ∧
    softQ b γ f v = (1/2:ℝ)*∫ s, Decay.angularDrift γ f v s ∂angleMeasure b := by
  have hm := impact_meas h.continuous v
  have hi := impact_int h hb hγ v
  have hj := (impact_integrable b γ v hm).mpr hi
  have he := impact_integral b γ v hm
  rw [integral_prod_symm _ hj,integral_prod _ hi] at he
  simp_rw [angle_drift_eq] at he
  have hu := hj.integral_prod_right
  simp_rw [angle_drift_eq] at hu
  refine ⟨hu,?_⟩
  rw [he,← collision_self b γ h.density,collision]
  simp_rw [Decay.paired,integral_const_mul]
  rfl

end Spread

end FengWangKac.Boltzmann
