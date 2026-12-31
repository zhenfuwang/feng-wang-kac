import FengWangKac.BoltzmannHSUWeak

/-! # A scalar comparison principle and the integrated moment identity on finite strips -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

/-- The drift need only be nonpositive in the interval being crossed.
No differentiability in time of the primitive is assumed. -/
theorem no_cross {F J : ℝ → ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable J volume 0 T)
    (he : ∀ t ∈ Icc 0 T, F t = F 0 + ∫ s in (0:ℝ)..t, J s)
    (h₀ : F 0 ≤ x) (hxy : x < y)
    (hd : ∀ s ∈ Icc 0 T, F s ∈ Icc x y → J s ≤ 0) :
    ∀ t ∈ Icc 0 T, F t < y := by
  have hc : ContinuousOn F (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact (continuousOn_const (c := F 0) |>.add h).congr he
  have hcl (a : ℝ) : IsCompact (Icc 0 T ∩ F ⁻¹' {a}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton)) inter_subset_left
  intro t ht
  by_contra! ht'
  have hy : (Icc 0 T ∩ F ⁻¹' {y}).Nonempty := by
    have hs := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc ht.1 (hc.mono hs)
      (show y ∈ Icc (F 0) (F t) from ⟨h₀.trans hxy.le,ht'⟩)
    exact ⟨a,hs ha,ha'⟩
  obtain ⟨r,hr⟩ := (hcl y).exists_isLeast hy
  have hrT : r ∈ Icc 0 T := hr.1.1
  have hr' : F r = y := hr.1.2
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hrT.2
  have hx : (Icc 0 r ∩ F ⁻¹' {x}).Nonempty := by
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hrT.1 (hc.mono hs)
      (show x ∈ Icc (F 0) (F r) from ⟨h₀,hxy.le.trans hr'.ge⟩)
    exact ⟨a,ha,ha'⟩
  have hc' : IsCompact (Icc 0 r ∩ F ⁻¹' {x}) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨q,hq⟩ := hc'.exists_isGreatest hx
  have hqr : q ∈ Icc 0 r := hq.1.1
  have hq' : F q = x := hq.1.2
  have hN : ∀ b ∈ Icc q r, J b ≤ 0 := by
    intro b hb
    have hbr : b ∈ Icc 0 r := ⟨hqr.1.trans hb.1,hb.2⟩
    refine hd b (hs hbr) ⟨?_,?_⟩
    · by_contra! hb'
      have hk := Icc_subset_Icc hbr.1 (le_refl r)
      obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hbr.2 ((hc.mono hs).mono hk)
        (show x ∈ Icc (F b) (F r) from ⟨hb'.le,hxy.le.trans hr'.ge⟩)
      have hbq : a ≤ b := le_trans (hq.2 ⟨hk ha,ha'⟩) hb.1
      exact hb'.ne ((le_antisymm ha.1 hbq) ▸ ha')
    by_contra! hb'
    have hk := Icc_subset_Icc (le_refl (0:ℝ)) hbr.2
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hbr.1 ((hc.mono hs).mono hk)
      (show y ∈ Icc (F 0) (F b) from ⟨h₀.trans hxy.le,hb'.le⟩)
    have hba := hbr.2.trans (hr.2 ⟨hs (hk ha),ha'⟩)
    exact hb'.ne (((le_antisymm hba ha.2) ▸ ha').symm)
  have hi' (a) (ha : a ∈ Icc 0 T) : IntervalIntegrable J volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le hT,uIcc_of_le ha.1]; exact Icc_subset_Icc le_rfl ha.2)
  have hn : (∫ s in q..r, J s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hqr.2]
    exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      fun b hb => hN b (Ioc_subset_Icc_self hb))
  rw [← intervalIntegral.integral_interval_sub_left (hi' _ hrT) (hi' _ (hs hqr))] at hn
  linarith only [hn,he r hrT,he q (hs hqr),hxy,hq',hr']

theorem load_time (n : ℕ) (hd : 0 ≤ d) (hu : HSE.Strip u T C a E) :
    IntervalIntegrable (fun s => variation n d (u s)) volume 0 T ∧
      moment n d (u T) = moment n d (u 0) + ∫ s in (0:ℝ)..T, variation n d (u s) := by
  obtain ⟨c,A,hg⟩ := hu.curve
  let B := collisionBound C (a/2) (hardScale hardSphere a)
  have hb : 0 ≤ B := by
    have h := (norm_nonneg _).trans (collision_bound (hg.bounds 0 (left_mem_Icc.mpr hu.time))
      (hg.density _ (left_mem_Icc.mpr hu.time)) 0)
    simpa [bell,B] using h
  have h₀ := half_pos hu.decay
  have hi : Integrable (bell ((1+d/(a/2/2))^n * B) (a/2/2)) :=
    (gaussian_integrable_velocity (half_pos h₀)).const_mul _
  have ht : Integrable (fun z : ℝ × Velocity =>
      load n d z.2 * Q sphereRate (u z.1) (u z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
    refine (hi.comp_snd _).mono' (((load_meas n d).comp measurable_snd).mul
      (measurable_Q sphereRate hu.measurable)).aestronglyMeasurable ?_
    have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 T)).prod volume, z.1 ∈ Icc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs)
    filter_upwards [hh] with z hz
    rw [norm_mul,Real.norm_of_nonneg (load_pos _ hd _).le]
    exact (mul_le_mul_of_nonneg_left
      (collision_bound (hg.bounds _ hz) (hg.density _ hz) z.2)
      (load_pos _ hd _).le).trans (load_bell n hd hb h₀ z.2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu.time).mpr ht.integral_prod_left,?_⟩
  have hI (s) (hs : s ∈ Icc 0 T) := (finite_loaded n hd (hg.bounds s hs) (hu.slice s)).density
  unfold variation
  rw [← sub_eq_iff_eq_add',moment,moment,
    ← integral_sub (hI _ (right_mem_Icc.mpr hu.time)) (hI _ (left_mem_Icc.mpr hu.time)),
    intervalIntegral.integral_of_le hu.time,integral_integral_swap
      (f := fun s v => load n d v * Q sphereRate (u s) (u s) v) ht]
  apply integral_congr_ae
  filter_upwards with v
  rw [loaded,loaded,← mul_sub,hu.equation T (right_mem_Icc.mpr hu.time) v,add_sub_cancel_left,
    intervalIntegral.integral_of_le hu.time,integral_const_mul]

end FengWangKac.Boltzmann.HSU
