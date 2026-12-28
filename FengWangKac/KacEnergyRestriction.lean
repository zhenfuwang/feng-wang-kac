import FengWangKac.KacLinearRate
import FengWangKac.ItoLocalization

/-! # Agreement of smooth energy cutoffs through second derivatives -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def restrictEnergy (m : ℕ) (f : Configuration N → ℝ) :=
  ((energyBump m) ∘ energy) * f

theorem restrictEnergy_test (m : ℕ) (hc : ContDiff ℝ ∞ f) :
    restrictEnergy m f ∈ KacTest.space N :=
  ⟨((energyBump m).contDiff.comp contDiff_energy).mul hc,
    (hasCompactSupport_comp_energy (energyBump m).hasCompactSupport).mul_right⟩

theorem restrictEnergy_germ {m : ℕ} (h : ‖energy V‖ ≤ m) (f : Configuration N → ℝ) :
    f =ᶠ[𝓝 V] restrictEnergy m f := by
  have ht : ‖energy V‖ < (m:ℝ) + 1 := by linarith
  filter_upwards [(contDiff_energy.continuous.norm.tendsto V).eventually
    (gt_mem_nhds ht)] with U hu
  have he : energyBump m (energy U) = 1 := by
    apply (energyBump m).one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_lt hu
  simp only [restrictEnergy,Pi.mul_apply,Function.comp_apply,he,one_mul]

theorem generator_germ (he : f =ᶠ[𝓝 V] g) : generator f V = generator g V := by
  simp only [generator,second,he.fderiv_eq,he.fderiv.fderiv_eq]

theorem noiseGradient_germ (he : f =ᶠ[𝓝 V] g) :
    noiseGradient f V = noiseGradient g V := by
  simp only [noiseGradient,he.fderiv_eq]

end FengWangKac.KacProcess
