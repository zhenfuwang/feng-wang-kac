import FengWangKac.BoltzmannDecayContactBound

/-! # Joint continuity and a one-sided derivative test at the final time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

theorem ClassicalFlow.joint (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  intro p hp
  let D := budget 12 b γ L
  have ht := (h.smooth _ hp.1).continuous
  have hh : Continuous (fun z : ℝ × Velocity =>
      D * |z.1-p.1| + |u p.1 z.2 - u p.1 p.2|) :=
    (continuous_const.mul (continuous_fst.sub continuous_const).abs).add
      ((ht.comp continuous_snd).sub continuous_const).abs
  have he := hh.continuousWithinAt (x := p)
    (s := Icc 0 T ×ˢ (univ : Set Velocity)) |>.tendsto
  simp only [sub_self,abs_zero,mul_zero,add_zero] at he
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hi := (h.gap hb hγ hp.1 hz.1).value z.2
  have hn : 0 ≤ D * |z.1-p.1| := mul_nonneg (budget_nonneg _ _ _ _) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  exact (abs_sub_le (u z.1 z.2) (u p.1 z.2) (u p.1 p.2)).trans
    (add_le_add (hi.trans (mul_le_of_le_one_right hn (tail_one _ _))) le_rfl)

theorem derivative_at_minimum {P : ℝ → ℝ} (ht : 0 < t) (hs : t ≤ T)
    (hd : HasDerivWithinAt P L (Icc 0 T) t)
    (hm : ∀ r ∈ Icc (0:ℝ) T, P t ≤ P r) : L ≤ 0 := by
  have hr : Ico (0:ℝ) t ⊆ Icc 0 T :=
    fun _ h => ⟨h.1,h.2.le.trans hs⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp (hd.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht] at hh
  apply le_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht] with r h
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r (hr h))) (sub_nonpos.mpr h.2.le)

theorem gaussian_far (c : ℝ) (ha : 0 < A) (hd : 0 < D) :
    ∃ R : ℝ, ∀ v : Velocity, R ≤ ‖v‖ → bell c A v ≤ D := by
  have he : Tendsto (fun x : ℝ => c * exp (-A*x^2)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha)
    simpa using (tendsto_exp_atBot.comp ht).const_mul c
  obtain ⟨R,hR⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hd))
  exact ⟨R,fun v hv => (hR ‖v‖ hv).le⟩

end Decay

end FengWangKac.Boltzmann
