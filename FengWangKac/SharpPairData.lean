import FengWangKac.SharpPairClip
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Quantitative inputs for a two-label entropy bound

The constant A includes the constants from Hölder's inequality and the
count and centered test estimates. The parameter θ is the reciprocal
of the even moment exponent. Densities are relative to μ and μ ⊗ μ.
-/

noncomputable section
open Real Set MeasureTheory
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α]

def bad (a : α → ℝ) := {x | ¬ ordinary (a x)}

def info (a : α → ℝ) (b : α × α → ℝ) (z : α × α) := Λ (b z) (a z.1 * a z.2)

def row (a : α → ℝ) (b : α × α → ℝ) (z : α × α) := Λ (b z) (a z.1)

def testSize (μ : Measure α) (m : ℝ) (h : α × α → ℝ) :=
  m^2 * ∫ z, h z ^ 2 ∂μ.prod μ

structure Data (μ : Measure α) (a : α → ℝ) (b : α × α → ℝ) (m A θ : ℝ) : Prop where
  count : 0 < m
  budget : 1 ≤ A
  exponent : θ ∈ Ioc (0 : ℝ) (1/2)
  meas_a : Measurable a
  meas_b : Measurable b
  nonneg_a : ∀ x, 0 ≤ a x
  nonneg_b : ∀ z, 0 ≤ b z
  symm : ∀ x y, b (x,y) = b (y,x)
  zeros : ∀ᵐ z ∂μ.prod μ, a z.1 * a z.2 = 0 → b z = 0
  int_a : Integrable a μ
  int_b : Integrable b (μ.prod μ)
  int_info : Integrable (info a b) (μ.prod μ)
  int_row : Integrable (row a b) (μ.prod μ)
  int_one : Integrable (fun x => Λ (a x) 1) μ
  one : m * (∫ x, Λ (a x) 1 ∂μ) ≤ A
  rows : ∀ U : Set α, MeasurableSet U →
    m^2 * (∫ z in U ×ˢ univ, row a b z ∂μ.prod μ) ≤ A * (m * μ.real U + (m * μ.real U)^θ)
  int_tail : IntegrableOn (fun z => b z * minusLog (a z.2)) (bad a ×ˢ bad a) (μ.prod μ)
  tail : m^2 * (∫ z in bad a ×ˢ bad a, b z * minusLog (a z.2) ∂μ.prod μ) ≤ A^4
  corr : ∀ (K : ℝ), 1 ≤ K → ∀ (h : α × α → ℝ), Measurable h →
    (∀ x y, h (x,y) = h (y,x)) → (∀ z, |h z| ≤ 1) →
    (∀ x, (∫ y, h (x,y)^2 ∂μ) ≤ K/m) →
    m^2 * (∫ z, h z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ) ≤
      A * (√(testSize μ m h) + √K * testSize μ m h ^ θ)

end FengWangKac.Sharp.Pair
