import FengWangKac.SharpFirstBudget
import FengWangKac.SharpTailInputs
import FengWangKac.ParticleScoreUnique

/-! # Time integrability of a common bound for frozen first-marginal tests -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {T t l L U H : ℝ} {f : Velocity → ℝ}

structure ScoreLaw (P : ℝ → Configuration n → ℝ) (A : ℝ → Configuration n → Configuration n)
    (T : ℝ) : Prop where
  count : 0 < n
  weak : IsWeakKacSolution P
  spatial : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
    HasWeakScore (P s) (A s) ∧ Integrable (dissipationDensity (P s) (A s))
  time : IntervalIntegrable (fun s => dissipation (P s) (A s)) volume 0 T
  moment : ∀ G H, Integrable (fun V => energyCost n G H (energy V) * P 0 V)

theorem scoreLaw (hn : 0 < n) (ht : 0 ≤ T) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hc : ContDiff ℝ 1 f) (hb : FluxBounds f U H)
    (hw : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity f)
    (ha : ∀ᵐ s ∂volume.restrict (Ioc 0 T), HasWeakScore (P s) (A s))
    (he : WeightedKacEntropyLaw P A) : ScoreLaw P A T := by
  obtain ⟨B,hB⟩ := tensor_scores hl hL hf hc hb hn hw h₀
  refine ⟨hn,hw,?_,he.full.time_integrable 0 T le_rfl ht,?_⟩
  · filter_upwards [ha,hB.spatial T] with s hs h
    exact ⟨hs,(h.1.integrable_dissipationDensity_iff hs).mp h.2⟩
  · intro G H
    have hd := solution_envelope hl hL hf hc.continuous hn hw h₀ (le_refl 0)
    exact energyCost_integrable hn (lt_min hl zero_lt_one)
      (zero_lt_one.trans (envelopeCost_gt_one l hL)) hd G H

def timeBudget (P : ℝ → Configuration n → ℝ) (A : ℝ → Configuration n → Configuration n)
    (G H s : ℝ) := (n:ℝ) * dissipation (P s) (A s) +
      ∫ V, energyCost n G H (energy V) * P 0 V

theorem ScoreLaw.timeBudget_integrable (h : ScoreLaw P A T) (ht : 0 ≤ T) (G H : ℝ) :
    IntegrableOn (timeBudget P A G H) (Ioc 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    ((h.time.const_mul _).add intervalIntegrable_const)

theorem ScoreLaw.budget_eq (h : ScoreLaw P A T) (G H : ℝ) (ht : 0 ≤ t)
    (hi : Integrable (dissipationDensity (P t) (A t))) :
    Integrable (budget (P t) (A t) G H) ∧
    (∫ V, budget (P t) (A t) G H V) = timeBudget P A G H t := by
  have hc : Continuous (energyCost n G H) := by
    simp_rw [show energyCost n G H = fun x => frozenConstant n (1/n) G H * (1+x)^2 from
      funext (energyCost_eq n G H)]
    fun_prop
  obtain ⟨hj,he⟩ := h.weak.preservesEnergyLaw ht _ hc.measurable (h.moment G H)
  refine ⟨(hi.const_mul _).add hj,?_⟩
  unfold budget timeBudget dissipation
  rw [integral_add (hi.const_mul _) hj,integral_const_mul,he]

end FengWangKac.Sharp.First
