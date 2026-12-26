import FengWangKac.SharpPowerMoving

/-!
# Fixed power and dissipation bounds

The tangent inequality for the logarithmic power integral controls both
its value at the halfway exponent and the relative entropy of the tilt.
Returning to the constant-exponent chain rule gives the dissipation bound.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {C L p₀ T : ℝ} {Ψ D J I : ℝ → ℝ → ℝ}

theorem secant_power_bound {r p u d M : ℝ} (hL : 0 ≤ L) (hm : 0 ≤ M)
    (hr : 1 < r) (hu : r ≤ 2) (hg : r - 1 ≤ p - r) (hl : -L ≤ u)
    (hone : u + (1 - r) * d ≤ 0) (hp : u + (p - r) * d ≤ M) :
    u ≤ M ∧ r * d - u ≤ 2 * ((M + L) / (r - 1)) + L := by
  have hr' := sub_pos.mpr hr
  have hpos : 0 ≤ (M + L) / (r - 1) := by positivity
  have ha : u ≤ M ∧ d ≤ (M + L) / (r - 1) := by
    rcases le_total d 0 with hd | hd
    · exact ⟨(le_of_add_le_of_nonneg_left hone
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) hd)).trans hm, hd.trans hpos⟩
    · refine ⟨le_of_add_le_of_nonneg_left hp (mul_nonneg (hr'.le.trans hg) hd),
        (le_div_iff₀ hr').mpr ?_⟩
      linarith only [hl,hp,mul_le_mul_of_nonneg_right hg hd]
  exact ⟨ha.1,sub_le_iff_le_add.mpr (by
    linarith only [hl, mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ r by linarith),
      mul_le_mul_of_nonneg_right hu hpos])⟩

theorem PowerEvolution.fixed (h : PowerEvolution C L p₀ T Ψ D J I)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 1 < p₀) (hu : p₀ ≤ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let r := fixedPower C p₀ T
    Ψ t r ≤ powerLogBound C L T ∧ r * D t r - Ψ t r ≤ powerEntropyBound C L p₀ T := by
  have hT := ht.1.trans ht.2
  obtain ⟨hr,hg,hup⟩ := fixedPower_gap hC hp ht
  have hr' : fixedPower C p₀ T ∈ Icc 1 p₀ := ⟨hr.le,hup⟩
  have hm : 0 ≤ powerLogBound C L T := by unfold powerLogBound; positivity
  refine secant_power_bound hL hm hr (hup.trans hu) hg (h.lower t ht _ hr') ?_ ?_
  · exact (h.support t ht _ hr' 1 ⟨le_rfl,hp.le⟩).trans (h.mass t ht)
  exact (h.support t ht _ hr' _ ⟨(one_lt_movingPower hC hp ht.1).le,
    movingPower_le hC hp ht.1⟩).trans (h.moving hC hL hp hu ht)

def powerDissipationBound (C L p₀ T : ℝ) :=
  C * (powerEntropyBound C L p₀ T + 1) * T + L / (fixedPower C p₀ T - 1)

theorem PowerEvolution.fixed_dissipation (h : PowerEvolution C L p₀ T Ψ D J I)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 1 < p₀) (hu : p₀ ≤ 2) (hT : 0 ≤ T) :
    let r := fixedPower C p₀ T
    IntervalIntegrable (fun s => J s r / 4) volume 0 T ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ J s r) ∧
      (∫ s in (0:ℝ)..T, J s r / 4) ≤ powerDissipationBound C L p₀ T := by
  let r := fixedPower C p₀ T
  let A := C * (powerEntropyBound C L p₀ T + 1)
  obtain ⟨hr,_,hu'⟩ := fixedPower_gap hC hp (right_mem_Icc.mpr hT)
  have hrm : r ∈ Icc 1 p₀ := ⟨hr.le,hu'⟩
  obtain ⟨hg,hj,he,hb⟩ := h.evolution (fun _ => r) (fun _ => 0) (fun _ _ => ⟨hr,hu'⟩)
    (fun s _ => hasDerivAt_const s r) continuousOn_const
  have hi := (hj.div_const 4).const_mul (r - 1)
  refine ⟨hj.div_const 4,hb.mono fun _ hs => hs.1,?_⟩
  have hcmp : (∫ s in (0:ℝ)..T, powerRate r 0 (D s r) (J s r) (I s r) +
      (r - 1) * (J s r / 4)) ≤ ((r - 1) * A) * T := by
    refine power_interval_le_constant hT (hg.add hi) ?_
    filter_upwards [hb,ae_restrict_mem measurableSet_Ioc] with s hs hst
    have hf := (h.fixed hC hL hp hu (Ioc_subset_Icc_self hst)).2
    refine (powerRate_le (v := 0) hr.le (hu'.trans hu) hs.1 hs.2).trans ?_
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right hf 1) hC) (sub_nonneg.mpr hr.le)
  rw [intervalIntegral.integral_add hg hi, intervalIntegral.integral_const_mul] at hcmp
  have hmin := h.lower T ⟨hT,le_rfl⟩ r hrm
  rw [he T ⟨hT,le_rfl⟩] at hmin
  have hpos : 0 < r - 1 := sub_pos.mpr hr
  change _ ≤ A * T + L / (r - 1)
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith only [hmin,hcmp,h.initial r hrm]

end FengWangKac.Sharp
