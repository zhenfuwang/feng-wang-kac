import FengWangKac.SharpGroupDeviation
import FengWangKac.SharpGroupCost

/-!
# Both bounds for a group of centered pair tests

The first estimate uses a Hilbert space indexed by the fixed labels.
The second takes a conditional moment with the fixed labels held constant.
The multiplier depends on a separate sample under the reference law.
The likelihood can depend on all three samples.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {U : α × α → E} {W : α → ℝ} {L : β → ℝ} {D : α × α → ℝ} {a P : ℝ}

abbrev groupLaw (μ : Measure α) (n m : ℕ) (ν : Measure β) :=
  (law μ n).prod ((law μ m).prod ν)

theorem averaged_label_cost [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : (Fin n → α) × ((Fin m → α) × β) → ℝ}
    (h : Budget (groupLaw μ n m ν) R (label W) P)
    (hm : 0 < m) (hb : 0 ≤ B) (hd : ∀ x, Envelope μ m r (fun y => D (x,y)) B)
    (hu : Measurable U) (hw : ∀ x, 0 ≤ W x)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W x * D (x,y))
    (hi : ∀ y, Integrable (fun x => U (x,y)) μ)
    (hl : Moment ν r (fun t => L t ^ 2) C) (hlm : Measurable L)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z^a * (block μ U z.1 z.2.1 * L z.2.2 ^ 2))
      (groupLaw μ n m ν) ∧
    (∫ z, R z^a * (block μ U z.1 z.2.1 * L z.2.2 ^ 2) ∂groupLaw μ n m ν) ≤
      ((4 + 2*symCost r) * rawCost r * C) * n * m * B * P := by
  have hh := columns_sample (n := n) hm hr hd hu.stronglyMeasurable hw he hl
  have hc := hl.scale
  have hs := rawCost_pos r
  obtain ⟨hi',he'⟩ := h.deviation_cost (by positivity : 0 ≤ C * rawCost r * (m*B))
    (columns_measurable hu hlm n m) hh ha hr har
  simp_rw [columns_square hi] at hi' he'
  exact ⟨hi',he'.trans_eq (by ring)⟩

theorem fixed_label_cost {R : (Fin m → α) × ((Fin n → α) × β) → ℝ}
    (h : Budget (groupLaw μ m n ν) R (label W) P)
    (hn : 0 < n) (hb : 0 ≤ B) (hd : ∀ y, Envelope μ n r (fun x => D (x,y)) B)
    (hu : StronglyMeasurable U) (hw : ∀ y, 0 ≤ W y)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W y * D (x,y))
    (hl : Moment ν r (fun t => L t ^ 2) C) (hlm : Measurable L)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z^a * (block μ U z.2.1 z.1 * L z.2.2 ^ 2))
      (groupLaw μ m n ν) ∧
    (∫ z, R z^a * (block μ U z.2.1 z.1 * L z.2.2 ^ 2) ∂groupLaw μ m n ν) ≤
      (2 * copyCost r * rawCost r * C) * n * m * B * P := by
  let g (z : (Fin m → α) × ((Fin n → α) × β)) := block μ U z.2.1 z.1 * L z.2.2 ^ 2
  have hgm : Measurable g := ((block_measurable (μ := μ) hu n m).comp
    (measurable_snd.fst.prodMk measurable_fst)).mul ((hlm.comp measurable_snd.snd).pow_const 2)
  have hh (Y : Fin m → α) : Moment ((law μ n).prod ν) r (fun z => g (Y,z))
      ((copyCost r * rawCost r * (n*B) * C) * statistic W univ Y) :=
    ((block_moment hn hr hd hu hw he Y).prod hl).enlarge (le_of_eq (by ring))
  have hc := hl.scale
  have hs := rawCost_pos r
  have ht := copyCost_pos r
  obtain ⟨hi',he'⟩ := h.anchor_cost
    (by positivity : 0 ≤ copyCost r * rawCost r * (n*B) * C) hgm hh ha hr har
  exact ⟨hi',he'.trans_eq (by ring)⟩

end FengWangKac.Sharp.Ghost
