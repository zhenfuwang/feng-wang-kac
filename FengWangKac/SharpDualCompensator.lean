import FengWangKac.SharpDualGroups
import FengWangKac.SharpDualDivergence

/-! # A compensating field supported on the active group -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split
open Ghost Rosenthal

variable {N n m r : ℕ} {μ : Measure Velocity} {R : Configuration N → ℝ}
  {a B D ε : ℝ} {Z : Configuration m → ℝ} {q : Configuration n → AffineMode}
  {U : Velocity → AffineMode} (e : Split N n m)

def compensator (ε : ℝ) (q : Configuration n → AffineMode)
    (V : Configuration N) :=
  place e (parallelField ε (active e V) (q (passive e V)))

def sampleCost (R : Configuration N → ℝ) (a : ℝ) (Z : Configuration m → ℝ)
    (q : Configuration n → AffineMode) (V : Configuration N) :=
  R V ^ a * (Z (active e V)^2 * ‖q (passive e V)‖^2)

def opposite (n : ℕ) (U : Velocity → AffineMode) (X : Configuration n) :=
  -(∑ i, U (X i))

theorem opposite_measurable (hu : Measurable U) : Measurable (opposite n U) :=
  (Finset.measurable_fun_sum (f := fun i (X : Configuration n) => U (X i)) univ
    fun i _ => hu.comp (measurable_pi_apply i)).neg

theorem compensator_measurable (ε : ℝ) (hq : Measurable q) :
    Measurable (compensator e ε q) := by
  have hm := (active_smooth e).continuous.measurable.prodMk
    (hq.comp (passive_smooth e).continuous.measurable)
  have hi (i : Fin m) := (measurable_parallelField ε i).comp hm
  have hh : Measurable (fun V => parallelField ε (active e V) (q (passive e V))) := by
    refine measurable_pi_lambda _ fun i => ?_
    simpa only [Function.comp_def] using hi i
  have hu := (place_measurable e).comp hh
  simpa only [Function.comp_def,compensator] using hu

theorem compensator_balances (V : Configuration N) (he : 0 < ell (active e V))
    (q : Configuration n → AffineMode) :
    modeSum V (compensator e 0 q V) = q (passive e V) := by
  rw [compensator,mode_place,parallelField_matches he]

theorem compensator_le (hN : 0 < N) (hm : N ≤ 4*m) (V : Configuration N)
    (he : 0 < ell (active e V)) (hε : 0 ≤ ε) (q : Configuration n → AffineMode) :
    dualCost V (compensator e ε q V) ≤
      64 / m * (fifth (active e V)^2 * ‖q (passive e V)‖^2) := by
  have ht := inverseCube_reserve hN hm (right e) V he
  have hu := parallelField_dual (V := active e V) (ε := ε)
    (by positivity) (q (passive e V))
  have hx := pow_le_pow_left₀ (inv_nonneg.mpr (add_nonneg hε he.le))
    (inv_anti₀ he (le_add_of_nonneg_left hε)) 2
  rw [compensator,cost_place]
  refine (mul_le_mul_of_nonneg_left hu (inverseCube_nonneg _)).trans ?_
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (sq_nonneg _))
    (by positivity) (by positivity)).trans_eq ?_
  change 64 * multiplier (active e V)^2 * _ = _
  rw [fifth_sq,multiplier_square,inverseCube,← inv_pow]
  ring

theorem opposite_cost [IsProbabilityMeasure μ]
    (h : Budget (law μ N) R (fun i V => ‖U (V i)‖^2) D)
    (hu : Measurable U) (hi : Integrable U μ) (he : (∫ x, U x ∂μ) = 0)
    (hz : Measurable Z) (hb : Moment (law μ m) r (fun t => Z t^2) B)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (sampleCost e R a Z (opposite n U)) (law μ N) ∧
      (∫ V, sampleCost e R a Z (opposite n U) V ∂law μ N) ≤
        (4 + 2*symCost r) * B * (n*D) := by
  have hp := join_law e μ
  have hx : Budget ((law μ n).prod (law μ m)) (fun z => R (joinBlocks e z))
      (label (fun x => ‖U x‖^2)) D := by
    have hy := h.pull hp (left e)
    have hh (z) (i) : joinBlocks e z (left e i) = z.1 i :=
      joinBlocks_apply e z (.inl i)
    simp only [hh] at hy
    exact hy
  rw [← hp.integrable_comp_emb (joinBlocks e).measurableEmbedding,← hp.integral_comp']
  simp only [Function.comp_def,sampleCost,active_join,passive_join,opposite,norm_neg]
  exact hx.reserve_cost hu.stronglyMeasurable hi he hz hb ha hr har

end FengWangKac.Sharp.DualFlux.Split
