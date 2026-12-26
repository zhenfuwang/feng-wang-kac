import FengWangKac.ShortLogInterval

/-! # The two directed heat segments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.ShortLog
open ShortHeat

variable {u : ℝ → Velocity → ℝ} {g : Velocity → ℝ} {α s c C T : ℝ}
  {a : InitialBounds}

theorem forward_derivative (h : LocalLandauInputs a u) (hg : Admissible α g)
    (hα : 0 < α) (hs : 0 < s) :
    HasDerivAt (fun r => pairing (u r) g r) (∫ v, rate (u s) g s 1 v) s :=
  pairing_time h hg hα hs (fun r => hasDerivAt_id' r) (by norm_num) hs

theorem backward_derivative (h : LocalLandauInputs a u) (hg : Admissible α g)
    (hα : 0 < α) (hs : 0 < s) (ht : s < T) :
    HasDerivAt (fun r => -pairing (u (T-r)) g r) (∫ v, rate (u (T-s)) g s (-1) v) s := by
  have hd (r : ℝ) : HasDerivAt (fun y => T-y) (-1) r := (hasDerivAt_id' r).const_sub T
  have hx := pairing_time h hg hα (sub_pos.mpr ht) hd (by norm_num)
    (show 0 < T-(T-s) by linarith)
  simpa only [Function.comp_def,sub_sub_cancel,neg_mul,mul_neg,mul_one,neg_neg,pairing]
    using (hx.comp s (hd s)).neg

theorem fixed_derivative (h : LocalLandauInputs a u) (hg : Admissible α g)
    (hα : 0 < α) (hs : 0 < s) (ht : 0 < T) :
    HasDerivAt (fun r => pairing (u r) g s) (∫ v, rate (u T) g s 0 v) T :=
  pairing_time h hg hα ht (fun r => hasDerivAt_const r s) (by norm_num) hs

theorem end_costs {L : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ∃ K > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ g, Admissible α g → ∀ s, 0 < s → 3*s ≤ 1/(64*π*L) → ∀ x y,
      Tendsto (fun r => pairing (u r) g r) (𝓝[>] 0) (𝓝 x) →
      Tendsto (fun r => pairing (u (3*s-r)) g r) (𝓝[>] 0) (𝓝 y) →
      x ≤ pairing (u s) g s + K ∧ pairing (u (2*s)) g s ≤ y + K := by
  let T := 1/(64*π*L)
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨c,hc,C,hC,hl⟩ := uniform_lower hL
  obtain ⟨K,hK,hb⟩ := scale_bound hα hT hC
  refine ⟨K,hK,?_⟩
  intro a he u h g hg s hs ht x y hx hy
  change 3 * s ≤ T at ht
  obtain ⟨M,_,_,hm⟩ := growth h hT
  have hstep := hb g hg s hs (by linarith)
  constructor
  · refine hstep (fun r => pairing (u r) g r) (fun r => ∫ v, rate (u r) g r 1 v) ?_ x hx
    intro r hr
    have hr' : r ≤ T := hr.2.trans (by linarith)
    exact ⟨forward_derivative h hg hα hr.1,rate_lower (hm r hr.1 hr') hc hC
      (hl he u h r hr.1 hr') hg hα hr.1 hr' (by norm_num)⟩
  · have hz : -y ≤ -pairing (u (3*s-s)) g s + K := by
      refine hstep (fun r => -pairing (u (3*s-r)) g r)
        (fun r => ∫ v, rate (u (3*s-r)) g r (-1) v) ?_ _ hy.neg
      intro r hr
      have hlt : r < 3*s := hr.2.trans_lt (by linarith)
      have hp := sub_pos.mpr hlt
      have hu : 3*s-r ≤ T := (sub_le_self _ hr.1.le).trans ht
      exact ⟨backward_derivative h hg hα hr.1 hlt,rate_lower (hm _ hp hu) hc hC
        (hl he u h _ hp hu) hg hα hr.1 (hlt.le.trans ht) (by norm_num)⟩
    rw [show 3*s-s = 2*s by ring] at hz
    linarith only [hz]

end FengWangKac.ShortLog
