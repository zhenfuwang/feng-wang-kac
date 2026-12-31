import FengWangKac.BoltzmannHSLwnAngle

/-! # Inverse-square uniform integrability of collision increments -/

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

theorem factor_small (hγ : VerySoft γ) (hr : 0 ≤ r) (hδ : r ≤ δ) :
    factor γ r ≤ δ^(γ+3) * (r^2)⁻¹ := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,factor]
  have he : factor γ r * r^2 = r^(γ+3) := by
    rw [rpow_add h,show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,rpow_natCast]
    unfold factor
    ring
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),he]
  exact Real.rpow_le_rpow hr hδ (by linarith [hγ.1])

theorem factor_large (hγ : VerySoft γ) (hδ : 0 < δ) (hr : δ ≤ r) :
    factor γ r ≤ δ^(γ+1) := by
  have hp := hδ.trans_le hr
  rw [factor,← Real.rpow_add_one hp.ne']
  exact Real.rpow_le_rpow_of_nonpos hδ hr (by linarith [hγ.2])

theorem factor_bound (hγ : VerySoft γ) (hr : 0 ≤ r) :
    factor γ r ≤ 1 + (r^2)⁻¹ := by
  rcases le_total r 1 with h|h
  · exact (factor_small hγ hr h).trans (by simp)
  exact (factor_large hγ one_pos h).trans (by simp; positivity)

theorem FisherLaw.hardy (hf : FisherLaw F I) (hij : i ≠ j) :
    Expected volume (fun V => (speed (extract i j V)^2)⁻¹ * F V) (I^2) := by
  simpa only [speed,relative,extract,add_zero] using
    (show Expected volume (fun V => (‖V i - (V j + 0)‖^2)⁻¹ * F V) (I^2) from
      ⟨(separated hf.integrable hf.nonneg hf.fisher hij 0).1,
       (separated hf.integrable hf.nonneg hf.fisher hij 0).2⟩)

theorem FisherLaw.factor_int (hf : FisherLaw F I) (hγ : VerySoft γ) (hij : i ≠ j) :
    Expected volume (fun V => factor γ (speed (extract i j V))*F V) (1 + I^2) := by
  have h : Expected volume F 1 := ⟨hf.integrable,hf.mass.le⟩
  have he := h.add (hf.hardy hij)
  have hm : Measurable (fun V => factor γ (speed (extract i j V))) := by
    have h := continuous_speed.comp (continuous_extract i j)
    unfold factor
    exact (h.measurable.pow_const _).mul h.measurable
  have hi : Integrable (fun V => factor γ (speed (extract i j V))*F V) := by
    refine he.integrable.mono' (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
    filter_upwards [hf.nonneg] with V hv
    rw [Real.norm_of_nonneg (mul_nonneg (factor_nonneg _ (speed_nonneg _)) hv)]
    exact (mul_le_mul_of_nonneg_right (factor_bound hγ (speed_nonneg _)) hv).trans_eq
      (by rw [add_mul,one_mul])
  refine ⟨hi,(integral_mono_ae hi he.integrable ?_).trans he.le⟩
  filter_upwards [hf.nonneg] with V hv
  exact (mul_le_mul_of_nonneg_right (factor_bound hγ (speed_nonneg _)) hv).trans_eq
    (by rw [add_mul,one_mul])

def price (b : Angular) (L I : ℝ) := (L * angularCost b) * (1+I^2)

theorem price_nonneg (b : Angular) (hL : 0 ≤ L) (I : ℝ) : 0 ≤ price b L I :=
  mul_nonneg (mul_nonneg hL (angularCost_nonneg _)) (by positivity)

theorem FisherLaw.integrated_step (hf : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (hij : i ≠ j) (ht : Lip G L) :
    Integrable (fun V => Boltzmann.step (full b γ) i j G V * F V) ∧
    |∫ V, Boltzmann.step (full b γ) i j G V * F V| ≤ price b L I := by
  have hh := (hf.factor_int hγ hij).scale (mul_nonneg ht.nonneg (angularCost_nonneg b))
  have hm := (measurable_step (full b γ) i j ht.cont.measurable).aestronglyMeasurable.mul
    hf.integrable.aestronglyMeasurable
  have hu : ∀ᵐ V ∂volume, ‖Boltzmann.step (full b γ) i j G V * F V‖ ≤
      (L*angularCost b)*(factor γ (speed (extract i j V))*F V) := by
    filter_upwards [hf.nonneg] with V hv
    rw [norm_mul,Real.norm_of_nonneg hv,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (step_bound ht hij hb γ V) hv
  refine ⟨hh.integrable.mono' hm hu,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hh.integrable hu).trans hh.le

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
