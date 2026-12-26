import FengWangKac.ParticleFisherTest
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The weighted L² space of particle tests

The embedding takes compactly supported C¹ vector fields to their
equivalence classes for F dV. All final identities are transferred
back to Lebesgue integrals. These transfers use nonnegativity only,
so zeros of the density need no special representatives.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.ParticleFisher

variable {N : ℕ} {F : Configuration N → ℝ}

def law (F : Configuration N → ℝ) : Measure (Configuration N) :=
  volume.withDensity (fun V => ENNReal.ofReal (F V))

theorem finite_law (hi : Integrable F) : IsFiniteMeasure (law F) :=
  isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem integral_law (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (g : Configuration N → ℝ) :
    (∫ V, g V ∂law F) = ∫ V, g V * F V := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with V hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul,mul_comm]

theorem integrable_law (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Configuration N → E} (hg : Integrable g (law F)) :
    Integrable (fun V => F V • g V) := by
  rw [law,integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr ?_
  filter_upwards [hn] with V hv
  rw [ENNReal.toReal_ofReal hv]

variable (μ : Measure (Configuration N)) [IsFiniteMeasure μ]

theorem test_mem (X : testSpace N) : MemLp X.val 2 μ :=
  (regular X).continuous.memLp_of_hasCompactSupport (compact X)

def toHilbert : testSpace N →ₗ[ℝ] Lp Velocity 2 μ where
  toFun X := (test_mem μ X).toLp X.val
  map_add' X Y := (test_mem μ X).toLp_add (test_mem μ Y)
  map_smul' c X := (test_mem μ X).toLp_const_smul c

theorem toHilbert_ae (X : testSpace N) :
    (fun V => (toHilbert μ X) V) =ᵐ[μ] X.val := (test_mem μ X).coeFn_toLp

theorem toHilbert_norm (X : testSpace N) :
    ‖toHilbert μ X‖ = √(∫ V, ‖X.val V‖ ^ 2 ∂μ) := by
  have he : ‖toHilbert μ X‖ ^ 2 = ∫ V, ‖X.val V‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [toHilbert_ae μ X] with V hv
    rw [hv,real_inner_self_eq_norm_sq]
  rw [← he,sqrt_sq (norm_nonneg _)]

theorem toHilbert_pair (y : Lp Velocity 2 μ) (X : testSpace N) :
    ⟪y,toHilbert μ X⟫_ℝ = ∫ V, ⟪y V,X.val V⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toHilbert_ae μ X] with V hv
  rw [hv]

theorem representative (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (y : Lp Velocity 2 (law F)) : Integrable (fun V => F V • y V) ∧
      Integrable (fun V => ‖y V‖ ^ 2 * F V) ∧ (∫ V, ‖y V‖ ^ 2 * F V) = ‖y‖ ^ 2 := by
  letI := finite_law hi
  refine ⟨integrable_law hi hn ((Lp.memLp y).integrable (by norm_num)),?_,?_⟩
  · have he := integrable_law hi hn (L2.integrable_inner (𝕜 := ℝ) y y)
    simpa only [real_inner_self_eq_norm_sq,smul_eq_mul,mul_comm] using he
  · rw [← real_inner_self_eq_norm_sq y,L2.inner_def,integral_law hi hn]
    simp only [real_inner_self_eq_norm_sq]

end FengWangKac.ParticleFisher
