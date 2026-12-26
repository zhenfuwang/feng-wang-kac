import FengWangKac.SharpGroupRemove
import FengWangKac.SharpGroupRectangular

/-!
# Cost of a centered pair test with the inverse eigenvalue

The argument of the kernel in the first position is averaged.
The scale can be placed at either argument. The two bounds share
one constant depending only on the reference and moment order.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {N : ℕ} {l H a P : ℝ} {f W : Velocity → ℝ} {R : Configuration N → ℝ}
  {U : Velocity × Velocity → E} {D : Velocity × Velocity → ℝ}

def pairCost (l H : ℝ) (r : ℕ) :=
  16*64*(((4 + 2*symCost r)*rawCost r*multiplierCost l H r) +
    (2*copyCost r*rawCost r*multiplierCost l H r))

theorem pairCost_pos (l H : ℝ) (r : ℕ) : 0 < pairCost l H r := by
  have ht := ellCost_pos l H (3*r)
  have hs := rawCost_pos r
  have hc := copyCost_pos r
  have hu := symCost_pos r
  unfold pairCost multiplierCost
  positivity

def Admissible (μ : Measure Velocity) (n r : ℕ) (U : Velocity × Velocity → E)
    (W : Velocity → ℝ) (D : Velocity × Velocity → ℝ) (B : ℝ) : Prop :=
  ((∀ x, Envelope μ n r (fun y => D (x,y)) B) ∧
    (∀ x y, ‖U (x,y)‖^2 ≤ W x * D (x,y)) ∧
    (∀ y, Integrable (fun x => U (x,y)) μ)) ∨
  ((∀ y, Envelope μ n r (fun x => D (x,y)) B) ∧
    (∀ x y, ‖U (x,y)‖^2 ≤ W y * D (x,y)))

theorem pair_test (hl : 0 < l) (hH : 0 < H) (hf : GaussianProfile l H f)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hN : 8*(3*(r:ℝ)+4) ≤ ↑(N/3)) (hu : Measurable U)
    (hw : ∀ x, 0 ≤ W x) (hb : 0 ≤ B)
    (h : Budget (law (hf.toPositiveDensity.law : Measure Velocity) N)
      R (fun i V => W (V i)) P)
    (hd : Admissible (hf.toPositiveDensity.law : Measure Velocity) (N/3) r U W D B) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (weightedRows μ R a U) (law μ N) ∧
      (∫ V, weightedRows μ R a U V ∂law μ N) ≤ pairCost l H r * B * P := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hn₀ : 6 ≤ N := by
    have hn₂ : (2:ℝ) ≤ ↑(N/3) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have : 2 ≤ N/3 := by exact_mod_cast hn₂
    omega
  obtain ⟨hn,h₁,h₂,⟨e⟩⟩ := layout_sizes hn₀
  have hk := hN.trans (Nat.cast_le.mpr h₂)
  have hk' : 8*((1:ℝ)+4) ≤ ↑(N-2*(N/3)) := by
    linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  have hm := multiplier_moment hl hH hr hk hf
  have hp : 0 ≤ P := (integral_nonneg (μ := law μ N)
    (fun V => hw (V ⟨0,by omega⟩))).trans (h.plain _)
  have hs := rawCost_pos r
  have hc := copyCost_pos r
  have hv := symCost_pos r
  have ht := hm.scale
  unfold pairCost
  rw [mul_assoc (16*64),mul_assoc (16*64)]
  refine remove_partition hl hH hf (by omega) h₁ (by omega) hk' e h.meas
    hu.stronglyMeasurable h.pos ?_
  intro d
  rcases hd with ⟨hd,he,hi⟩ | ⟨hd,he⟩
  · obtain ⟨hi',he'⟩ := rectangular_first h d hn hb hd hu hw he hi hm measurable_multiplier
      ha hr har
    refine ⟨hi',he'.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb) hp) (by positivity)
  · obtain ⟨hi',he'⟩ := rectangular_second h d hn hb hd hu.stronglyMeasurable hw he hm
      measurable_multiplier ha hr har
    refine ⟨hi',he'.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hb) hp) (by positivity)

end FengWangKac.Sharp.Ghost
