import FengWangKac.ScoreReference
import FengWangKac.FrozenBound

/-!
# Spatial integration by parts at a frozen reference time

The one-particle density in the logarithmic test need not correspond
to the time of the particle law. The same absolute score works at
every frozen time, which permits dominated convergence.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {G H K : ℝ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {A : Configuration N → Configuration N}

private theorem pair_frozen (hp : ∀ v, 0 < f v) (V p : Configuration N)
    {i j : Fin N} (hne : i ≠ j) :
    pairRemainder f V (p - productScore f V) i j =
      pairGenerator (logTensor f) V i j +
        ⟪p i - p j, collisionFlux f (V i) (V j)⟫_ℝ := by
  rw [pairRemainder, ← pairGenerator_logTensor hp hne, Pi.sub_apply, Pi.sub_apply,
    sub_sub_sub_comm, inner_sub_left]
  have he : pairCost V (productScore f V) i j =
      ⟪productScore f V i - productScore f V j, collisionFlux f (V i) (V j)⟫_ℝ := rfl
  rw [he]
  ring

private theorem remainder_frozen (hN : 0 < N) (hp : ∀ v, 0 < f v)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) (V : Configuration N) :
    (N : ℝ) * remainderDensity f F (shiftScore f A) V =
      kacGenerator (logTensor f) V * F V + frozenPairing f V (A V) * F V := by
  have he := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := Ioi i) rfl fun j hj => pair_frozen hp V (A V) (mem_Ioi.mp hj).ne
  simp only [remainderDensity, shiftScore, he, sum_add_distrib, pairGenerator,
    kacGenerator, frozenPairing]
  field_simp

theorem HasWeakScore.frozen (h : HasWeakScore F A) (hN : 0 < N) (hi : Integrable F)
    (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ 1 (logGradient f)) (hb : FluxBounds f G H) :
    Integrable (fun V => kacGenerator (logTensor f) V * F V) ∧
    Integrable (fun V => frozenPairing f V (A V) * F V) ∧
    (∫ V, kacGenerator (logTensor f) V * F V) = - ∫ V, frozenPairing f V (A V) * F V := by
  have hr := h.relative hi hs hc.continuous
  have hd (i j : Fin N) (hne : i ≠ j) := hr.integrable_directed hi hn hs hb hne
  obtain ⟨hir, hz⟩ := hr.remainder_zero hs hc hb hd
  have hgen : Integrable (fun V => kacGenerator (logTensor f) V * F V) := by
    simp only [kacGenerator, div_mul_eq_mul_div, sum_mul]
    refine Integrable.div_const (integrable_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun j hj => ?_))) _
    have hij := (mem_Ioi.mp hj).ne
    have ht := ((hd i j hij).add (hd j i hij.symm)).sub
      (integrable_productScore_pairCost hb hi hs i j)
    apply ht.congr
    filter_upwards with V
    simp only [Pi.add_apply, Pi.sub_apply]
    have he := pairGenerator_logTensor hp hij V
    unfold pairDefect pairGenerator at he
    linear_combination -F V * he
  have hfr : Integrable (fun V => frozenPairing f V (A V) * F V) := by
    apply ((hir.const_mul (N : ℝ)).sub hgen).congr
    filter_upwards with V
    rw [Pi.sub_apply, remainder_frozen hN hp]
    ring
  refine ⟨hgen,hfr,eq_neg_iff_add_eq_zero.mpr ?_⟩
  rw [← integral_add hgen hfr]
  simp_rw [← remainder_frozen hN hp F A]
  rw [integral_const_mul, hz, mul_zero]

end FengWangKac
