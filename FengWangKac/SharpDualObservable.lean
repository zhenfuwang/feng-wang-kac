import FengWangKac.SharpDualCentered

/-! # Second moments of the affine observable under both densities -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n : ℕ} {l H D : ℝ} {f g : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration n → ℝ}

theorem mode_moment (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hφ : Measurable φ)
    (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity))
    (hb : (∫ x, cost φ x ∂(hf.toPositiveDensity.law : Measure Velocity)) ≤ D)
    {s : Velocity → ℝ} (hs : ∀ x, 0 ≤ s x) (is : Integrable s) (ms : (∫ x, s x) = 2)
    (ix : Integrable (fun x => cost φ x * s x)) (bx : (∫ x, cost φ x * s x) ≤ D) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (fun x => ‖modeResponse μ φ x‖^2 * s x) ∧
    (∫ x, ‖modeResponse μ φ x‖^2 * s x) ≤ 6 * farCost l H 1 * D := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hc := farCost_nonneg hl hh (r := 1) zero_lt_one
  let k := 2 * farCost l H 1
  have hk : 0 ≤ k := mul_nonneg zero_le_two hc
  have hY := ((is.const_mul D).add'' ix).const_mul k
  have hu (x) : ‖modeResponse μ φ x‖^2 * s x ≤ k * (D * s x + cost φ x * s x) :=
    (mul_le_mul_of_nonneg_right ((modeResponse_square hl hh hf hφ hi x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hb le_rfl) zero_le_two) hc)) (hs x)).trans_eq (by unfold k; ring)
  have hx : Integrable (fun x => ‖modeResponse μ φ x‖^2 * s x) := by
    refine hY.mono' (((modeResponse_measurable hφ).norm.pow_const 2).aestronglyMeasurable.mul
      is.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hs x))]
    exact hu x
  refine ⟨hx,(integral_mono hx hY hu).trans ?_⟩
  rw [integral_const_mul,integral_add (is.const_mul _) ix,integral_const_mul,ms]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl bx) hk).trans_eq (by unfold k; ring)

theorem mode_budget (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (h : Likelihood hf.toPositiveDensity P R) (hn : 1 ≤ n) (hi : Integrable P)
    (hp : 0 ≤ᵐ[volume] P) (he : ExchangeableDensity P)
    (hg : g =ᵐ[volume] oneVelocity hn P) (ig : Integrable g) (mg : (∫ x, g x) = 1)
    (h₀ : ∀ v, 0 ≤ g v) (hc : Continuous φ)
    (ix : Integrable (fun v => cost φ v * (g v + f v)))
    (bx : (∫ v, cost φ v * (g v + f v)) ≤ D) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (modeResponse μ φ) μ ∧ (∫ x, modeResponse μ φ x ∂μ) = 0 ∧
    Budget (law μ n) R (fun i V => ‖modeResponse μ φ (V i)‖^2) (6 * farCost l H 1 * D) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  obtain ⟨hj,hb⟩ := h.budget hn hi hp he hg ig (cost_measurable hc)
    (fun v => metricSq_nonneg _ _) h₀ ix bx
  obtain ⟨hu,hv⟩ := modeResponse_centered hl hh hf hc.measurable hj
  have hD := (eval_integral hj (firstIndex hn)).symm.trans_le (hb.plain _)
  have hm : (∫ x, g x + f x) = 2 := by
    rw [integral_add ig hf.toPositiveDensity.integrable,mg,hf.toPositiveDensity.mass]
    norm_num
  obtain ⟨iL,bL⟩ := mode_moment hl hh hf hc.measurable hj hD
    (fun x => add_nonneg (h₀ x) (hf.pos x).le) (ig.add'' hf.toPositiveDensity.integrable)
    hm ix bx
  exact ⟨hu,hv,(h.budget hn hi hp he hg ig
    ((modeResponse_measurable hc.measurable).norm.pow_const 2) (fun v => sq_nonneg _)
    h₀ iL bL).2⟩

end FengWangKac.Sharp.DualFlux
