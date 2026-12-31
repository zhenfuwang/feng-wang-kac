import FengWangKac.BoltzmannHSLwmTranslation

/-! # Uniform approximation in total variation at fixed particle order -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open Sums

private theorem negation {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] : μ.IsNegInvariant := by infer_instance

local instance : (volume : Measure (Configuration n)).IsNegInvariant := negation volume

theorem bump_bound (m : ℕ) (V : Configuration n) :
    particleBump m V * ‖V‖ ≤ particleBump m V * scale m := by
  by_cases h : particleBump m V = 0
  · simp [h]
  have hs : V ∈ Function.support (particleBump m) := h
  rw [particleBump_support,Metric.mem_ball,dist_zero_right] at hs
  exact mul_le_mul_of_nonneg_left hs.le (particleBump_nonneg _ _)

theorem local_error (hf : Integrable F) (m : ℕ) (V : Configuration n) :
    |particleMollify m F V - F V| ≤ ∫ Z, particleBump m Z * |F (V-Z)-F V| := by
  have hp : Integrable (fun W => particleBump m (V-W)) :=
    (particleBump_integrable m).comp_sub_left V
  have h : particleMollify m F V - F V = ∫ Z, particleBump m Z * (F (V-Z)-F V) := by
    rw [← integral_sub_left_eq_self _ volume V]
    simp_rw [sub_sub_cancel,mul_sub]
    have hi : Integrable (fun W => particleBump m (V-W)*F W) :=
      particleMollify_integrand hf.locallyIntegrable m V
    have hu : Integrable (fun W => particleBump m (V-W)*F V) := hp.mul_const (F V)
    exact ((congrArg (fun y => particleMollify m F V - y) (by
      rw [integral_mul_const,particleBump_shift_mass,one_mul] :
        F V = ∫ W, particleBump m (V-W)*F V))).trans (integral_sub hi hu).symm
  rw [h]
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp only [abs_mul,abs_of_nonneg (particleBump_nonneg _ _)]

theorem FisherLaw.approximation (hf : FisherLaw F I) (m : ℕ) :
    (∫ V, |particleMollify m F V - F V|) ≤ scale m * (n*I) := by
  let P := fun Z V => particleBump m Z * |F (V-Z)-F V|
  let Q := fun Z : Configuration n => particleBump m Z * (scale m * (n*I))
  have hm : AEStronglyMeasurable (Function.uncurry P) (volume.prod volume) := by
    have ht : MeasurePreserving (fun p : Configuration n × Configuration n => (p.2-p.1,p.1))
        volume volume := (measurePreserving_sub_prod _ _).comp Measure.measurePreserving_swap
    have h₁ := hf.integrable.aestronglyMeasurable
    have h₂ := h₁.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp ht.quasiMeasurePreserving)
    have h₃ : AEStronglyMeasurable (fun p : Configuration n × Configuration n => F p.2)
        (volume.prod volume) := h₁.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    simp only [P,← Real.norm_eq_abs]
    exact (((particleBump_smooth m).continuous.comp continuous_fst).aestronglyMeasurable).mul
      (h₂.sub h₃).norm
  refine average_bound (π₀ := volume) (P := P) (Q := Q) hm
    (fun Z V => mul_nonneg (particleBump_nonneg _ _) (abs_nonneg _)) ?_
    ⟨(particleBump_integrable m).mul_const _,?_⟩ (fun _ => abs_nonneg _)
    (local_error hf.integrable m)
  · intro Z
    have hI := hf.level
    have h : Expected volume (fun V => |F (V-Z)-F V|) (‖Z‖*(n*I)) :=
      ⟨((hf.integrable.comp_sub_right Z).sub hf.integrable).abs,hf.translation Z⟩
    refine (h.scale (particleBump_nonneg m Z)).trans ?_
    unfold Q
    rw [← mul_assoc,← mul_assoc (particleBump m Z) (scale m)]
    exact mul_le_mul_of_nonneg_right (bump_bound _ _) (by positivity)
  · unfold Q
    rw [integral_mul_const,particleBump_mass,one_mul]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
