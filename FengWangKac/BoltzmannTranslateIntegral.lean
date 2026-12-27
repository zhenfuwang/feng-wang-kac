import FengWangKac.BoltzmannThermalDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of bounded smooth translates against a probability measure -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
open InnerProductSpace
variable {a' : ℝ}

def translateIntegral (μ : Measure Velocity) (φ : Velocity → E) (x : Velocity) :=
  ∫ y, φ (x-y) ∂μ

variable [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] in
theorem translate_integrable (hc : Continuous φ) (hb : ∀ v, ‖φ v‖ ≤ C) (x : Velocity) :
    Integrable (fun y => φ (x-y)) μ :=
  Integrable.of_bound (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable _
    (ae_of_all _ fun _ => hb _)

theorem translate_continuous (hc : Continuous φ) (hb : ∀ v, ‖φ v‖ ≤ C) :
    Continuous (translateIntegral μ φ) := by
  unfold translateIntegral
  exact continuous_of_dominated (fun x => (translate_integrable (μ := μ) hc hb x).1)
    (fun x => ae_of_all _ fun _ => hb _)
    (integrable_const C) (ae_of_all _ fun _ => hc.comp (continuous_id.sub continuous_const))

theorem translate_derivative [CompleteSpace E] (hd : Differentiable ℝ φ)
    (hc : Continuous (fderiv ℝ φ))
    (hb : ∀ v, ‖φ v‖ ≤ C) (hh : ∀ v, ‖fderiv ℝ φ v‖ ≤ D) (x : Velocity) :
    HasFDerivAt (translateIntegral μ φ) (translateIntegral μ (fderiv ℝ φ) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => φ (x-y)) (F' := fun x y => fderiv ℝ φ (x-y))
    zero_lt_one (Eventually.of_forall fun v =>
      (translate_integrable hd.continuous hb v).aestronglyMeasurable)
    (translate_integrable hd.continuous hb x)
    (translate_integrable hc hh x).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ => hh _) (integrable_const D) ?_
  filter_upwards with y z _
  exact (hd (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)

theorem TestBound.translate_first (h : TestBound f C) :
    fderiv ℝ (translateIntegral μ f) = translateIntegral μ (fderiv ℝ f) :=
  funext fun x => (translate_derivative (h.smooth.differentiable (by norm_num))
    (h.smooth.continuous_fderiv (by norm_num)) h.value h.first x).fderiv

theorem TestBound.translate_second (h : TestBound f C) :
    fderiv ℝ (fderiv ℝ (translateIntegral μ f)) =
      translateIntegral μ (fderiv ℝ (fderiv ℝ f)) := by
  have hd := h.smooth.fderiv_right (m := 1) (by norm_num)
  rw [h.translate_first]
  exact funext fun x => (translate_derivative (hd.differentiable le_rfl)
    (hd.continuous_fderiv le_rfl) h.first h.second x).fderiv

theorem TestBound.translate_smooth (h : TestBound f C) :
    ContDiff ℝ 2 (translateIntegral μ f) := by
  have hd := h.smooth.fderiv_right (m := 1) (by norm_num)
  rw [show (2 : WithTop ENat) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun x => (translate_derivative (h.smooth.differentiable (by norm_num))
    hd.continuous h.value h.first x).differentiableAt,by simp,?_⟩
  rw [h.translate_first,contDiff_one_iff_fderiv]
  have he := translate_derivative (μ := μ) (hd.differentiable le_rfl)
    (hd.continuous_fderiv le_rfl) h.first h.second
  refine ⟨fun x => (he x).differentiableAt,?_⟩
  rw [funext fun x => (he x).fderiv]
  exact translate_continuous (hd.continuous_fderiv le_rfl) h.second

end FengWangKac.Boltzmann
