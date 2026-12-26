import FengWangKac.SharpFirstFamily
import FengWangKac.SharpFirstTest

/-! # Continuity in the test time for the particle contribution -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {A : ℝ → Configuration n → Configuration n}
  {T G H : ℝ} {ψ g : ℝ → Velocity → ℝ}

theorem TestFamily.pairing (k : TestFamily ψ T) (V p : Configuration n) :
    ContinuousOn (fun t => frozenPairing (weight (ψ t)) V p) (Ioc 0 T) := by
  apply ContinuousOn.div_const
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  simp only [collisionFlux,weight_gradient]
  have hd := (k.continuous (V i)).sub (k.continuous (V j))
  exact continuousOn_const.inner (continuousOn_const.smul
    (hd.sub (((continuousOn_const.inner (𝕜 := ℝ) hd).div_const _).smul continuousOn_const)))

theorem ScoreLaw.particle (h : ScoreLaw P A T) (ht : 0 ≤ T)
    (he : ∀ t, 0 ≤ t → ExchangeableDensity (P t))
    (hg : ∀ t, 0 ≤ t → g t =ᵐ[volume] oneVelocity h.count (P t))
    (k : TestFamily ψ T) :
    FrozenLaw g ψ (fun s r => weakRate (P s) (A s) (ψ r)) T := by
  obtain ⟨G,H,hb⟩ := k.bounds
  constructor
  · intro a b ha hab hT
    have hu : b ∈ Ioc 0 T := ⟨ha.trans_lt hab,hT⟩
    exact h.increment ha hab.le hT he hg (k.smooth b hu) (k.compact b hu) (hb b hu)
  · refine ⟨fun s => timeBudget P A G H s / n,
      (h.timeBudget_integrable ht G H).div_const _,?_⟩
    filter_upwards [h.spatial,ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hn := h.weak.nonneg s hmem.1.le
    obtain ⟨hy,heq⟩ := h.budget_eq G H hmem.1.le hs.2
    let X (r : ℝ) (V : Configuration n) :=
      frozenPairing (weight (ψ r)) V (A s V) * P s V
    have hi (r) (hr : r ∈ Ioc 0 T) : Integrable (X r) :=
      frozen_integrable h.count hs.1 (h.weak.integrable hmem.1.le) hn
        (weight_pos _) (weight_reg (k.smooth r hr)) (hb r hr)
        (log_weight_smooth (k.smooth r hr) _) hy
    have hd (r) (hr : r ∈ Ioc 0 T) :
        ∀ᵐ V ∂volume, ‖X r V‖ ≤ budget (P s) (A s) G H V :=
      budget_bound h.count (A s) hn (hb r hr)
    have hc : ContinuousOn (fun r => ∫ V, X r V) (Ioc 0 T) :=
      continuousOn_of_dominated (fun r hr => (hi r hr).aestronglyMeasurable)
        hd hy (ae_of_all _ fun V => (k.pairing V (A s V)).mul continuousOn_const)
    refine ⟨hc.neg.div_const _,fun r hr => ?_⟩
    rw [weakRate,signedRate,norm_div,norm_neg,Real.norm_natCast,← heq]
    exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hy (hd r hr))
      (Nat.cast_nonneg _)

end FengWangKac.Sharp.First
