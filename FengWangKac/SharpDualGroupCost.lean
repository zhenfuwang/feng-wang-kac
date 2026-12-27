import FengWangKac.SharpDualExpense
import FengWangKac.SharpDualCompensator

/-! # Uniform dual and divergence costs on a complementary group -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux.Split
open Rosenthal Ghost

variable {N n m r : ℕ} {μ : Measure Velocity} {R : Configuration N → ℝ}
  {a B D l L G H : ℝ} {q : Configuration n → AffineMode}
  {U : Velocity → AffineMode} {f : Velocity → ℝ} (e : Split N n m)

theorem compensator_expense (hn : 0 < N) (hm : N ≤ 4*m)
    (hr : Measurable R) (hp : 0 ≤ᵐ[law μ N] R) (hq : Measurable q)
    (he : ∀ᵐ V ∂law μ N, 0 < ell (active e V))
    (hi : Integrable (sampleCost e R a fifth q) (law μ N))
    (hb : (∫ V, sampleCost e R a fifth q V ∂law μ N) ≤ B) :
    ExpenseBound μ R a (compensator e 0 q) (64 / m * B) := by
  refine expense_of_le hr hp (compensator_measurable e 0 hq)
    (hi.const_mul (64/(m:ℝ))) ?_ ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  filter_upwards [hp,he] with V hv hV
  exact (mul_le_mul_of_nonneg_left (compensator_le e hn hm V hV le_rfl q)
    (Real.rpow_nonneg hv a)).trans_eq (by unfold sampleCost; ring)

structure GroupBound (μ : Measure Velocity) (R : Configuration N → ℝ) (a : ℝ)
    (f : Velocity → ℝ) (q : Configuration n → AffineMode) (B : ℝ) : Prop where
  active_pos : ∀ᵐ V ∂law μ N, 0 < ell (active e V)
  meas : Measurable q
  dual : ExpenseBound μ R a (compensator e 0 q) B
  div_int : Integrable (sampleCost e R a (divWeight f) q) (law μ N)
  div_bound : (∫ V, sampleCost e R a (divWeight f) q V ∂law μ N) ≤ B

def groupCost (l L G : ℝ) (r : ℕ) :=
  4 * (4 + 2 * symCost r) * (64 * eigenCost l L 5 r + divCost l L G r)

theorem groupCost_pos (l L G : ℝ) (r : ℕ) : 0 < groupCost l L G r := by
  have := eigenCost_pos l L 5 r
  have := divCost_pos l L G r
  have := symCost_pos r
  unfold groupCost
  positivity

private theorem group_le {x y : ℝ} (hm : 0 < m) (hn : n ≤ 4*m)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hD : 0 ≤ D) :
    x / m * (n*D) ≤ 4*y*D := by
  rw [← mul_assoc,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hD
  have hu : (n:ℝ) ≤ 4*m := by exact_mod_cast hn
  exact (mul_le_mul hxy hu (Nat.cast_nonneg _) (hx.trans hxy)).trans_eq (by ring)

theorem opposite_bound (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hd : Differentiable ℝ f) (hx : FluxBounds f G H)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hN : 0 < N) (hm : N ≤ 4*m) (hn : n ≤ 4*m) (hk : 8*(5*(r:ℝ)+4) ≤ m)
    (h : Budget (law (hf.toPositiveDensity.law : Measure Velocity) N)
      R (fun i V => ‖U (V i)‖^2) D)
    (hu : Measurable U) (hi : Integrable U (hf.toPositiveDensity.law : Measure Velocity))
    (he : (∫ x, U x ∂(hf.toPositiveDensity.law : Measure Velocity)) = 0) :
    GroupBound e (hf.toPositiveDensity.law : Measure Velocity) R a f (opposite n U)
      (groupCost l L G r * D) := by
  let μ := (hf.toPositiveDensity.law : Measure Velocity)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hh : 0 < m := by omega
  have hD : 0 ≤ D := (integral_nonneg (μ := law μ N)
    (fun V => sq_nonneg ‖U (V ⟨0,hN⟩)‖)).trans (h.plain _)
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht := (ell_subsample hl hL (b := 1) zero_lt_one
    (by linarith only [hk,hr₁] : 8*((1:ℝ)+4) ≤ m) hf (right e)).1
  have hq := opposite_measurable (n := n) hu
  obtain ⟨i₁,b₁⟩ := opposite_cost e h hu hi he fifth_measurable (fifth_moment hl hL hr hk hf)
    ha hr har
  obtain ⟨i₂,b₂⟩ := opposite_cost e h hu hi he (divWeight_measurable hx)
    (divWeight_moment (n := m) hl hL hr (by linarith [Nat.cast_nonneg (α := ℝ) r]) hf hx hd)
    ha hr har
  have w := compensator_expense e hN hm h.meas h.pos hq ht i₁ b₁
  have := eigenCost_pos l L 5 r
  have := divCost_pos l L G r
  have := symCost_pos r
  refine ⟨ht,hq,⟨w.meas,w.int,w.bound.trans ?_⟩,i₂,b₂.trans ?_⟩
  · unfold groupCost
    rw [← mul_assoc (64 / (m:ℝ)),div_mul_eq_mul_div,mul_assoc 4]
    exact group_le hh hn (by positivity) (by
      rw [mul_add]; linarith only [show 0 ≤ (4+2*symCost r)*divCost l L G r by positivity]) hD
  · unfold groupCost
    rw [← mul_div_assoc,mul_assoc 4]
    exact group_le hh hn (by positivity) (by
      rw [mul_add]; exact le_add_of_nonneg_left (by positivity)) hD

end FengWangKac.Sharp.DualFlux.Split
