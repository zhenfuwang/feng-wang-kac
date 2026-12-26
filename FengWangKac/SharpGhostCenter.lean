import FengWangKac.SharpGhostJensen
import FengWangKac.SharpGhostValue
import FengWangKac.SharpGhostFiber

/-!
# The auxiliary ghost bound for centered Hilbert-valued sums

The auxiliary variable is shared by all coordinates and may also
occur in the likelihood. The only required integrals of the scales
are under the reference law and under the likelihood.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : β → Fin n → α → E} {W : Fin n → α → ℝ}
  {R : β → (Fin n → α) → ℝ}

variable [CompleteSpace E]

def deviation (μ : Measure α) (U : β → Fin n → α → E) (X : Fin n → α) (t : β) :=
  value (U t) X - ∫ Y, value (U t) Y ∂law μ n

omit [CompleteSpace E] in
theorem deviation_measurable
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1)) :
    StronglyMeasurable (fun z : (Fin n → α) × β => deviation μ U z.1 z.2) :=
  hu.sub ((hu.integral_prod_left' (μ := law μ n)).comp_measurable measurable_snd)

theorem arbitrary_mass_deviation
    (hX : ∀ᵐ X ∂law μ n, Sample ν U W r X)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hm : Measurable (fun z : (Fin n → α) × β => R z.2 z.1))
    (hp : ∀ᵐ z ∂(law μ n).prod ν, 0 ≤ R z.2 z.1)
    (hi : Integrable (fun z => R z.2 z.1) ((law μ n).prod ν))
    (hw : Integrable (scaleSum W) (law μ n))
    (hh : Integrable (fun X => (∫ t, R t X ∂ν) * scaleSum W X) (law μ n))
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z.2 z.1 ^ a * ‖deviation μ U z.1 z.2‖^2) ((law μ n).prod ν) ∧
      (∫ z, R z.2 z.1 ^ a * ‖deviation μ U z.1 z.2‖^2 ∂(law μ n).prod ν) ≤
        (∫ X, (∫ t, R t X ∂ν) * scaleSum W X ∂law μ n) +
          ((∫ z, R z.2 z.1 ∂(law μ n).prod ν) + 2 + 2*symCost r) * ∫ X, scaleSum W X ∂law μ n := by
  obtain ⟨hd,he⟩ := double_integral hX hu hm hp hi hw hh ha hr har
  have hv := value_integrable hX hu hw hr
  have hme := ((hm.pow_const a).mul
    ((deviation_measurable (μ := μ) hu).norm.measurable.pow_const 2)).stronglyMeasurable
  have hp' : ∀ᵐ t ∂ν, ∀ᵐ X ∂law μ n, 0 ≤ R t X :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  suffices h : ∀ᵐ t ∂ν, ∀ᵐ X ∂law μ n,
      0 ≤ R t X ^ a * ‖deviation μ U X t‖^2 ∧
        R t X ^ a * ‖deviation μ U X t‖^2 ≤
          ∫ Y, left (U t) (R t) a (X,Y) ∂law μ n by
    obtain ⟨h₁,h₂⟩ := fiber_domination hme hd h
    exact ⟨h₁,h₂.trans he⟩
  filter_upwards [hp',hd.prod_left_ae,hv.prod_left_ae] with t ht hi hv
  filter_upwards [ht,hi.prod_right_ae] with X hp hi
  have hn := Real.rpow_nonneg hp a
  exact ⟨mul_nonneg hn (sq_nonneg _),centered_norm (value (U t) X) hn hv hi⟩

theorem weighted_deviation
    (hX : ∀ᵐ X ∂law μ n, Sample ν U W r X)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hm : Measurable (fun z : (Fin n → α) × β => R z.2 z.1))
    (hp : ∀ᵐ z ∂(law μ n).prod ν, 0 ≤ R z.2 z.1)
    (hi : Integrable (fun z => R z.2 z.1) ((law μ n).prod ν))
    (hone : (∫ z, R z.2 z.1 ∂(law μ n).prod ν) = 1)
    (hw : Integrable (scaleSum W) (law μ n))
    (hh : Integrable (fun X => (∫ t, R t X ∂ν) * scaleSum W X) (law μ n))
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z.2 z.1 ^ a * ‖deviation μ U z.1 z.2‖^2) ((law μ n).prod ν) ∧
      (∫ z, R z.2 z.1 ^ a * ‖deviation μ U z.1 z.2‖^2 ∂(law μ n).prod ν) ≤
        (∫ X, (∫ t, R t X ∂ν) * scaleSum W X ∂law μ n) +
          (3 + 2*symCost r) * ∫ X, scaleSum W X ∂law μ n := by
  obtain ⟨h₁,h₂⟩ := arbitrary_mass_deviation hX hu hm hp hi hw hh ha hr har
  rw [hone,show (1:ℝ)+2=3 by norm_num] at h₂
  exact ⟨h₁,h₂⟩

end FengWangKac.Sharp.Ghost
