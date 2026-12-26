import FengWangKac.SharpPowerMoving

/-!
# Logarithmic chain rule for an integral primitive

A strictly positive primitive with integrable rate has logarithmic rate
equal to its original rate divided by its value. The proof uses the two
endpoint tangents of the logarithm on short intervals and uniform
continuity of the reciprocal. It applies without pointwise time derivatives.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace FengWangKac.Sharp

variable {T a b δ ε : ℝ} {z g : ℝ → ℝ}

private theorem subinterval (hg : IntervalIntegrable g volume 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable g volume a b := by
  apply hg.mono_set
  rw [uIcc_of_le hab,uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

private theorem integral_partition (hδ : 0 < δ) (hT : 0 ≤ T) (f : ℝ → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b - a ≤ δ →
      |f b - f a| ≤ ∫ s in a..b, g s)
    (hg : IntervalIntegrable g volume 0 T) :
    |f T - f 0| ≤ ∫ s in (0:ℝ)..T, g s := by
  have step (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (ht : b ≤ T) (hn : b ≤ n * δ) :
      |f b - f 0| ≤ ∫ s in (0:ℝ)..b, g s := by
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hn
      simp [hb.antisymm hn |>.symm]
    | succ n ih =>
      rcases hb.eq_or_lt with he|hp
      · simp [← he]
      rcases le_total b δ with h₁|h₁
      · exact h 0 b le_rfl hp ht (by simpa using h₁)
      have h₂ : b-δ ≤ n * δ := by push_cast at hn; linarith
      have h₃ := sub_nonneg.mpr h₁
      have h₄ := sub_lt_self b hδ
      have h₅ := h₄.le.trans ht
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (subinterval hg le_rfl h₃ h₅) (subinterval hg h₃ h₄.le ht)]
      refine (abs_sub_le (f b) (f (b - δ)) (f 0)).trans ?_
      rw [add_comm]
      exact add_le_add (ih _ h₃ h₅ h₂) (h _ _ h₃ h₄ ht (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  exact step n T hT le_rfl ((div_lt_iff₀ hδ).mp hn).le

private theorem tangent_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ x⁻¹ * (y - x) := by
  rw [← log_div hy.ne' hx.ne',mul_sub,inv_mul_cancel₀ hx.ne',← div_eq_inv_mul]
  exact log_le_sub_one_of_pos (div_pos hy hx)

private theorem integral_log_error (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hw : b - a ≤ δ)
    (hg : IntervalIntegrable g volume 0 T)
    (hi : IntervalIntegrable (fun s => (z s)⁻¹ * g s) volume 0 T)
    (he : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, g s)
    (hd : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y ≤ δ → dist (z x)⁻¹ (z y)⁻¹ ≤ ε)
    {c : ℝ} (hc : c ∈ Icc a b) :
    |(z c)⁻¹ * (z b - z a) - ∫ s in a..b, (z s)⁻¹ * g s| ≤
      ∫ s in a..b, ε * |g s| := by
  have hz : z b - z a = ∫ s in a..b, g s := by
    rw [he b ⟨ha.trans hab,hb⟩,he a ⟨ha,hab.trans hb⟩,add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (subinterval hg le_rfl (ha.trans hab) hb)
      (subinterval hg le_rfl ha (hab.trans hb))
  have hi' := subinterval hg ha hab hb
  rw [hz,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi'.const_mul _) (subinterval hi ha hab hb),
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi'.abs.const_mul ε)
  filter_upwards with s hs
  have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
  have hd' := hd c (Icc_subset_Icc ha hb hc) s (Icc_subset_Icc ha hb hs') (by
    rw [Real.dist_eq]
    exact abs_le.mpr (by constructor <;> linarith [hs'.1,hs'.2,hc.1,hc.2]))
  rw [Real.dist_eq] at hd'
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right hd' (abs_nonneg _)

theorem log_integral_chain (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (hz : ∀ t ∈ Icc 0 T, 0 < z t)
    (he : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, g s) :
    IntervalIntegrable (fun s => (z s)⁻¹ * g s) volume 0 T ∧
    (∀ t ∈ Icc 0 T, log (z t) = log (z 0) + ∫ s in (0:ℝ)..t, (z s)⁻¹ * g s) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hT] at hcont
  have hc : ContinuousOn z (Icc 0 T) := (continuousOn_const.add hcont).congr he
  have hinv : ContinuousOn (fun s => (z s)⁻¹) (Icc 0 T) :=
    hc.inv₀ (fun s hs => (hz s hs).ne')
  have hi := hg.continuousOn_mul (by rwa [uIcc_of_le hT] : ContinuousOn
    (fun s => (z s)⁻¹) (uIcc 0 T))
  refine ⟨hi,?_⟩
  intro t ht
  let f := fun x => log (z x) - ∫ s in (0:ℝ)..x, (z s)⁻¹ * g s
  have hbound (ε : ℝ) (hε : 0 < ε) :
      |f t - f 0| ≤ ε * ∫ s in (0:ℝ)..t, |g s| := by
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hinv) ε hε
    rw [← intervalIntegral.integral_const_mul]
    refine integral_partition hδ ht.1 f ?_ ((subinterval hg le_rfl ht.1 ht.2).abs.const_mul ε)
    intro a b ha hab hb hw
    have ht' := hb.trans ht.2
    have h₁ := hz a ⟨ha,hab.le.trans ht'⟩
    have h₂ := hz b ⟨ha.trans hab.le,ht'⟩
    have herr {c : ℝ} (h : c ∈ Icc a b) := integral_log_error ha hab.le ht' hw hg hi he hd h
    have hsub := intervalIntegral.integral_interval_sub_left
      (subinterval hi le_rfl (ha.trans hab.le) ht') (subinterval hi le_rfl ha (hab.le.trans ht'))
    apply abs_le.mpr
    unfold f
    constructor
    · linarith only [hsub,tangent_log h₂ h₁,(abs_le.mp (herr (right_mem_Icc.mpr hab.le))).1]
    · linarith only [hsub,tangent_log h₁ h₂,(abs_le.mp (herr (left_mem_Icc.mpr hab.le))).2]
  have hpos : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := hpos.mul_const (∫ s in (0:ℝ)..t, |g s|)
  rw [zero_mul] at hlim
  have hzero := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ h => hbound _ h)
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  simp only [f,intervalIntegral.integral_same,sub_zero] at heq
  exact sub_eq_iff_eq_add.mp heq

end FengWangKac.Sharp
