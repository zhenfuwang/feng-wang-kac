import FengWangKac.SharpFirstScoreLaw

/-!
# The unrestricted frozen identity for a logarithmic product test

Test the weak evolution with energy cutoffs and apply the localized
score identity. Both the cutoff errors at the endpoints and the flux
error vanish by dominated convergence.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {T t G H : ℝ} {f : Velocity → ℝ}

def signedRate (P : Configuration n → ℝ) (A : Configuration n → Configuration n)
    (f : Velocity → ℝ) := - ∫ V, frozenPairing f V (A V) * P V

theorem ScoreLaw.frozen (h : ScoreLaw P A T) (ht : t ∈ Icc 0 T)
    (hp : ∀ v, 0 < f v) (hc : ContDiff ℝ 1 (logGradient f))
    (hb : FluxBounds f G H) (hs : ContDiff ℝ ∞ (logTensor (N := n) f))
    (hi : ∀ s, 0 ≤ s → Integrable (fun V => logTensor f V * P s V)) :
    IntervalIntegrable (fun s => signedRate (P s) (A s) f) volume 0 t ∧
    (∫ s in (0:ℝ)..t, signedRate (P s) (A s) f) =
      (∫ V, logTensor f V * P t V) - ∫ V, logTensor f V * P 0 V := by
  let φ (m : ℕ) := (cut m ∘ @energy n) * logTensor f
  let b (m : ℕ) := (∫ V, cut m (energy V) * (logTensor f V * P t V)) -
    ∫ V, cut m (energy V) * (logTensor f V * P 0 V)
  let X (m : ℕ) (s : ℝ) := ∫ V, kacGenerator (φ m) V * P s V
  have hb' := (cut_dominated (hi t ht.1)).2.sub (cut_dominated (hi 0 le_rfl)).2
  refine PowerLocal.limit_time (X := X) (b := b) ht
    (h.timeBudget_integrable (ht.1.trans ht.2) G H) hb' ?_ ?_ ?_
  · filter_upwards with m
    have he := h.weak.weak (φ m) (((cut_smooth m).comp contDiff_energy).mul hs)
      (cut_compact m).mul_right t ht.1
    refine ⟨he.2.1,?_⟩
    unfold b X
    rw [eq_sub_iff_add_eq,add_comm]
    simpa only [φ,Pi.mul_apply,Function.comp_apply,mul_assoc] using he.2.2.symm
  · filter_upwards with m
    filter_upwards [h.spatial,ae_restrict_mem measurableSet_Ioc] with s hsc hmem
    have hn := h.weak.nonneg s hmem.1.le
    obtain ⟨hy,he⟩ := h.budget_eq G H hmem.1.le hsc.2
    have hr := localized_frozen h.count hsc.1 (h.weak.integrable hmem.1.le) hn hp hc hb hs m
    unfold X φ
    rw [hr.2,abs_neg,← Real.norm_eq_abs,← he]
    apply norm_integral_le_of_norm_le hy
    filter_upwards [budget_bound h.count (A s) hn hb] with V hv
    rw [norm_mul,Real.norm_of_nonneg (cut_mem _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _).2).trans hv
  · filter_upwards [h.spatial,ae_restrict_mem measurableSet_Ioc] with s hsc hmem
    have hn := h.weak.nonneg s hmem.1.le
    have hi' := h.weak.integrable hmem.1.le
    have hy := (h.budget_eq G H hmem.1.le hsc.2).1
    have hw := frozen_integrable h.count hsc.1 hi' hn hp hc hb hs hy
    exact (cut_dominated hw).2.neg.congr' (Eventually.of_forall fun m =>
      (localized_frozen h.count hsc.1 hi' hn hp hc hb hs m).2.symm)

end FengWangKac.Sharp.First
