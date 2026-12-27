import FengWangKac.SharpBalanceShift

/-! # The mean Coulomb difference paired against the relative score -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

open Rosenthal Ghost

theorem response_second (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun v => ‖response μ φ v‖^2 * g v) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  obtain ⟨hi,hb⟩ := t.budget h
  have hv := (eval_integral hi (firstIndex h.positive)).symm.trans_le (hb.plain _)
  have hs := h.profile.toPositiveDensity
  have hu : (∫ v, g v + f v) = 2 := by
    rw [integral_add t.int hs.integrable,t.mass,hs.mass]; norm_num
  have ht := (mode_moment h.lower h.upper h.profile t.cont.measurable hi hv
    (fun v => add_nonneg (t.pos v) (hs.pos v).le) (t.int.add'' hs.integrable)
    hu t.cost_int t.bound).1
  have hm := (response_measurable (μ := μ) t.cont.measurable).norm.pow_const 2
  refine ht.mono' (hm.aestronglyMeasurable.mul t.int.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (t.pos v))]
  refine mul_le_mul ?_ (le_add_of_nonneg_right (hs.pos v).le) (t.pos v) (sq_nonneg _)
  rw [modeResponse,pullback_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

def responseTerm (μ : Measure Velocity) (φ : Velocity → Velocity)
    (S : Configuration N → Configuration N) (V : Configuration N) :=
  ∑ i, ⟪S V i,response μ φ (V i)⟫_ℝ

def localForm (μ : Measure Velocity) (s : Velocity → ℝ) (φ : Velocity → Velocity) :=
  ∫ v, ⟪φ v,response μ φ v⟫_ℝ * s v

theorem response_action (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    Integrable (fun V => responseTerm μ φ (shiftScore f A) V * P V) ∧
    (∫ V, responseTerm μ φ (shiftScore f A) V * P V) =
      N * localForm μ (g+f) φ := by
  intro μ φ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have ht (i) := shifted_pair h t hs hb (response_measurable (μ := μ) t.cont.measurable)
    (response_second h t) i
  simp only [responseTerm,sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (ht i).1]
  have he (i) : (∫ V, ⟪shiftScore f A V i,response μ φ (V i)⟫_ℝ * P V) =
      localForm μ (g+f) φ := (ht i).2.2
  trans ∑ _i : Fin N, localForm μ (g+f) φ
  · exact sum_congr rfl fun i _ => he i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end FengWangKac.Sharp.Balance
