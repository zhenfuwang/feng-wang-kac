import FengWangKac.SharpGroupMerge

/-!
# Reference-space bounds for centered rectangular samples
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {N k : ℕ} {U : α × α → E} {W : α → ℝ} {R : (Fin N → α) → ℝ}
  {L : (Fin k → α) → ℝ} {D : α × α → ℝ} {P a : ℝ}

theorem rectangular_first [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : Budget (law μ N) R (fun i V => W (V i)) P) (e : Layout N n k)
    (hn : 0 < n) (hb : 0 ≤ B) (hd : ∀ x, Envelope μ n r (fun y => D (x,y)) B)
    (hu : Measurable U) (hw : ∀ x, 0 ≤ W x)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W x * D (x,y))
    (hi : ∀ y, Integrable (fun x => U (x,y)) μ)
    (hl : Moment (law μ k) r (fun t => L t ^ 2) C) (hlm : Measurable L)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun V => groupWeight R a L e V * rectangular μ U e V) (law μ N) ∧
      (∫ V, groupWeight R a L e V * rectangular μ U e V ∂law μ N) ≤
        (n:ℝ)^2 * (((4 + 2*symCost r)*rawCost r*C) * B * P) := by
  have hp := Layout.merge_law e μ
  have h₁ := averaged_label_cost (h.first_labels e) hn hb hd hu hw he hi hl hlm ha hr har
  rw [← hp.integrable_comp_emb (Layout.merge e).measurableEmbedding,← hp.integral_comp']
  simp only [Function.comp_def,groupWeight_merge,rectangular_merge]
  have hm (x y z : ℝ) : x^a * y^2 * z = x^a * (z * y^2) := by ring
  simp_rw [hm]
  exact ⟨h₁.1,h₁.2.trans_eq (by ring)⟩

theorem rectangular_second
    (h : Budget (law μ N) R (fun i V => W (V i)) P) (e : Layout N n k)
    (hn : 0 < n) (hb : 0 ≤ B) (hd : ∀ y, Envelope μ n r (fun x => D (x,y)) B)
    (hu : StronglyMeasurable U) (hw : ∀ y, 0 ≤ W y)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W y * D (x,y))
    (hl : Moment (law μ k) r (fun t => L t ^ 2) C) (hlm : Measurable L)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun V => groupWeight R a L e V * rectangular μ U e V) (law μ N) ∧
      (∫ V, groupWeight R a L e V * rectangular μ U e V ∂law μ N) ≤
        (n:ℝ)^2 * ((2*copyCost r*rawCost r*C) * B * P) := by
  have hp := Layout.merge_law (Layout.reverse e) μ
  have h₁ := fixed_label_cost (h.first_labels (Layout.reverse e)) hn hb hd hu hw he hl hlm ha hr har
  have h₂ (z : Triple α n k) :
      groupWeight R a L e (Layout.merge (Layout.reverse e) z) =
        R (Layout.merge (Layout.reverse e) z)^a * L z.2.2 ^ 2 :=
    groupWeight_merge R a L (Layout.reverse e) z
  rw [← hp.integrable_comp_emb (Layout.merge (Layout.reverse e)).measurableEmbedding,
    ← hp.integral_comp']
  simp only [Function.comp_def,h₂,rectangular_reverse]
  have hm (x y z : ℝ) : x^a * y^2 * z = x^a * (z * y^2) := by ring
  simp_rw [hm]
  exact ⟨h₁.1,h₁.2.trans_eq (by ring)⟩

end FengWangKac.Sharp.Ghost
