import FengWangKac.SharpDualDeviation
import FengWangKac.SharpDualInput

/-! # The scalar duality bound for the remainder after the skew cancellation -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

variable {k : ℕ}

def scalarCost (l L G H : ℝ) (r : ℕ) := (4 + 2*symCost r) * skewCost l L G H r

theorem Frame.scalar_cost (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (hn : 0 < n) (e : Layout N n k) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let T := fun V => crossPairs e (scalarRows μ (Skew.remainder f φ) V)
    Integrable (fun V => R V ^ (2-p) * T V ^ 2) (law μ N) ∧
      (∫ V, R V ^ (2-p) * T V ^ 2 ∂law μ N) ≤ scalarCost l L G H r * D := by
  intro μ T
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  obtain ⟨hi,hb⟩ := t.budget h
  have hc := remainder_column h.flux t.cont hi
    (bracket_power h.lower h.upper h.profile (by decide : 0 < 8)).1
  have hx := (hb.first_labels e).deviation_cost
    (div_nonneg (skewCost_nonneg h.lower h.upper G H h.order) (Nat.cast_nonneg n))
    (rowFamily_meas (remainder_measurable h.flux t.cont))
    (rowFamily_sample h.lower h.upper h.profile hn h.order h.flux t.cont)
    (sub_nonneg.mpr h.subquad) h.order h.match_order
  have hp := Layout.merge_law e μ
  rw [← hp.integrable_comp_emb (Layout.merge e).measurableEmbedding,← hp.integral_comp']
  simp only [Function.comp_def,T,scalarRows_merge (μ := μ) e hc]
  simp only [Real.norm_eq_abs,sq_abs] at hx
  refine ⟨hx.1,hx.2.trans_eq ?_⟩
  unfold scalarCost
  field_simp

theorem Frame.scalar_rectangle (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (hn : 0 < n) (e : Layout N n k) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (fun V => crossPairs e (scalarRows μ (Skew.remainder f φ) V))
      (√(M * (scalarCost l L G H r * D))) := by
  intro μ
  obtain ⟨it,bt⟩ := h.scalar_cost t hn e
  obtain ⟨iu,bu⟩ := h.ratio.weighted h.power h.power_bound
    (scalarRows_meas (remainder_measurable h.flux t.cont) e) it bt
  exact ⟨iu,le_sqrt_of_sq_le (by rw [sq_abs]; exact bu)⟩

theorem Frame.secondary_rate (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (fun V => totalPairs (scalarRows μ (Skew.remainder f φ) V))
      (4 * √(M * scalarCost l L G H r) * √D) := by
  intro μ
  have ht := h.third
  obtain ⟨hn,hs,_,⟨e⟩⟩ := layout_sizes (N := N) (by omega)
  rw [mul_assoc 4,← sqrt_mul' _ (t.nonneg h.profile.toPositiveDensity),mul_assoc M]
  exact total_of_cross h.two hn hs e (h.scalar_rectangle t hn)

end FengWangKac.Sharp.DualFlux
