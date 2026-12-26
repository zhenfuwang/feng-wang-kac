import FengWangKac.MovingTestTimeData

/-!
# Diagonal integration from two families of frozen tests

A path along two sides of each dyadic square gives an exact increment
of the diagonal pairing. The first time variable is the density time and
the second is the test time. Advancing the test first keeps every frozen
spatial test strictly away from zero. Separate continuity and a common
integrable bound suffice to pass to the diagonal.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac.MovingTestTime

variable {A B D : ℝ → ℝ → ℝ} {T : ℝ}

/-- The increment with the test frozen at the right endpoint, followed
algebraically by the increment with the density frozen at the left. -/
def RectangleLaw (A B D : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
    IntegrableOn (fun s => B s b + D a s) (Ioc a b) ∧
    (∫ s in Ioc a b, B s b + D a s) = A b b - A a a

private theorem join {a m b : ℝ} (hl : a ≤ m) (hr : m ≤ b) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a m)) (hg : IntegrableOn g (Ioc m b)) :
    let h := fun s => if s ≤ m then f s else g s
    IntegrableOn h (Ioc a b) ∧
    (∫ s in Ioc a b, h s) = (∫ s in Ioc a m, f s) + ∫ s in Ioc m b, g s := by
  let h := fun s => if s ≤ m then f s else g s
  have h₁ : EqOn h f (Ioc a m) := fun _ hx => if_pos hx.2
  have h₂ : EqOn h g (Ioc m b) := fun _ hx => if_neg (not_le.mpr hx.1)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
    (hf.congr_fun h₁.symm measurableSet_Ioc)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (hg.congr_fun h₂.symm measurableSet_Ioc)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (hl.trans hr)).mp (hi.trans hj), ?_⟩
  have he := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (hl.trans hr),
    setIntegral_congr_fun measurableSet_Ioc h₁, setIntegral_congr_fun measurableSet_Ioc h₂] at he
  exact he.symm

private theorem rectangles (hlaw : RectangleLaw A B D T) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ q : ℝ → ℝ, IntegrableOn q (Ioc a b) ∧
      (∫ s in Ioc a b, q s) = A b b - A a a ∧
      ∀ s ∈ Ioc a b, ∃ u ∈ Ioc 0 T, ∃ v ∈ Icc 0 T,
        ‖u-s‖ ≤ (b-a) * (1/2 : ℝ) ^ n ∧ ‖v-s‖ ≤ (b-a) * (1/2 : ℝ) ^ n ∧
        q s = B s u + D v s := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨hi,he⟩ := hlaw a b ha hab hb
    refine ⟨_,hi,he,fun s hs =>
      ⟨b, ⟨ha.trans_lt hab,hb⟩, a, ⟨ha,hab.le.trans hb⟩, ?_, ?_, rfl⟩⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2), pow_zero, mul_one]
      exact sub_le_sub_left hs.1.le _
    · rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.1.le), pow_zero, mul_one]
      linarith [hs.2]
  | succ n ih =>
    let m := (a + b) / 2
    have h₁ : a < m := by unfold m; linarith
    have h₂ : m < b := by unfold m; linarith
    obtain ⟨q₁,i₁,e₁,t₁⟩ := ih ha h₁ (h₂.le.trans hb)
    obtain ⟨q₂,i₂,e₂,t₂⟩ := ih (ha.trans h₁.le) h₂ hb
    obtain ⟨hi,he⟩ := join h₁.le h₂.le i₁ i₂
    refine ⟨_, hi, he.trans (by rw [e₁,e₂]; ring), fun s hs => ?_⟩
    by_cases hsm : s ≤ m
    · rw [if_pos hsm, show (b-a) * (1/2 : ℝ) ^ (n+1) = (m-a) * (1/2 : ℝ) ^ n by
        unfold m; ring]
      exact t₁ s ⟨hs.1,hsm⟩
    · rw [if_neg hsm, show (b-a) * (1/2 : ℝ) ^ (n+1) = (b-m) * (1/2 : ℝ) ^ n by
        unfold m; ring]
      exact t₂ s ⟨lt_of_not_ge hsm,hs.2⟩

/-- Integration along the diagonal requires no continuity in the density time
of the generator term, and no time derivative at the initial endpoint. -/
theorem diagonal (hT : 0 < T) (hlaw : RectangleLaw A B D T)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Ioc 0 T))
    (hc : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ContinuousOn (B s) (Ioc 0 T) ∧ ContinuousOn (fun v => D v s) (Icc 0 T) ∧
      ∀ u ∈ Ioc 0 T, ∀ v ∈ Icc 0 T, ‖B s u + D v s‖ ≤ m s) :
    IntegrableOn (fun s => B s s + D s s) (Ioc 0 T) ∧
    (∫ s in Ioc 0 T, B s s + D s s) = A T T - A 0 0 := by
  choose q hi he hstep using fun n => rectangles hlaw n le_rfl hT le_rfl
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      Tendsto (fun n => q n s) atTop (𝓝 (B s s + D s s)) := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    choose u hu v hv hnu hnv heq using fun n => hstep n s hmem
    have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have hconv : Tendsto (fun n : ℕ => (T-0)*(1/2 : ℝ)^n) atTop (𝓝 0) := by
      simpa using hd.const_mul (T-0)
    have tu : Tendsto u atTop (𝓝[Ioc 0 T] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hnu hconv), Eventually.of_forall hu⟩
    have tv : Tendsto v atTop (𝓝[Icc 0 T] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hnv hconv), Eventually.of_forall hv⟩
    exact (((hs.1 s hmem).tendsto.comp tu).add
      ((hs.2.1 s ⟨hmem.1.le,hmem.2⟩).tendsto.comp tv)).congr'
        (Eventually.of_forall fun n => (heq n).symm)
  have hmeas := fun n => (hi n).aestronglyMeasurable
  constructor
  · apply hm.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact hs.2.2 s hmem s ⟨hmem.1.le,hmem.2⟩
  · have hbound (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ‖q n s‖ ≤ m s := by
      filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with s hs hmem
      obtain ⟨u,hu,v,hv,_,_,heq⟩ := hstep n s hmem
      rw [heq]
      exact hs.2.2 u hu v hv
    exact tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence m hmeas hm hbound hlim)
      (by simpa only [he] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => A T T - A 0 0) atTop _))

end FengWangKac.MovingTestTime
