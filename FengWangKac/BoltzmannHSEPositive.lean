import FengWangKac.BoltzmannHSEPicard

/-! # Positivity at a fixed point and a lower Gaussian on the entire time step -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


/-- As long as the primitive stays nonnegative it satisfies the same loss
bound as its positive part. The survival estimate rules out a first zero. -/
theorem unclip {y J : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hK : 0 ≤ K)
    (hi : IntervalIntegrable J volume 0 T)
    (hy : ∀ t ∈ Icc 0 T, y t = max (c + ∫ r in (0:ℝ)..t, J r) 0)
    (hl : ∀ t ∈ Icc 0 T, -J t ≤ K * y t) :
    ∀ t ∈ Icc 0 T, y t = c + (∫ r in (0:ℝ)..t, J r) ∧ c * exp (-K*t) ≤ y t := by
  let H (t : ℝ) := c + ∫ r in (0:ℝ)..t, J r
  have h₀ : H 0 = c := by simp [H]
  have hcont : ContinuousOn H (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact continuousOn_const.add h
  let S := Icc (0:ℝ) T ∩ H ⁻¹' Iic 0
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have survive (t : ℝ) (ht : t ∈ Icc 0 T) (hb : ∀ r ∈ Icc 0 t, 0 ≤ H r) :
      c * exp (-K*t) ≤ H t := by
    rw [← h₀]
    apply survival (J := J) ht.1 hK hb
    · intro r _
      rw [h₀]
    intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    have hz : y r = H r := (hy r hr').trans (max_eq_left (hb r hr))
    rw [← hz]
    exact hl _ hr'
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < H t := by
    by_contra! h
    obtain ⟨s,hs,hmin⟩ := hS.exists_isLeast ⟨t,ht,h⟩
    have hb (r : ℝ) (hr : r ∈ Icc 0 s) : 0 ≤ H r := by
      by_contra! hn
      have hm : Icc (0:ℝ) r ⊆ Icc 0 T := Icc_subset_Icc_right (hr.2.trans hs.1.2)
      obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hr.1 (hcont.mono hm)
        (show (0:ℝ) ∈ Icc (H r) (H 0) from ⟨hn.le,h₀.symm ▸ hc.le⟩)
      have hsa : s ≤ a := hmin (show a ∈ S from ⟨hm ha,he.le⟩)
      have har : a = r := le_antisymm ha.2 (hr.2.trans hsa)
      exact hn.ne (har ▸ he)
    exact (mul_pos hc (exp_pos _)).not_ge ((survive s hs.1 hb).trans hs.2)
  intro t ht
  have he : y t = H t := (hy t ht).trans (max_eq_left (hp t ht).le)
  exact ⟨he,(survive t ht (fun _ hr => (hp _ ⟨hr.1,hr.2.trans ht.2⟩).le)).trans_eq he.symm⟩

theorem Cone.loss (hu : Cone u T C a) (ht : t ∈ Icc 0 T) (v : Velocity) :
    -Q sphereRate (u t) (u t) v ≤ (pressure C a * linearEnergy v) * u t v :=
  (hu.enlarged ht).loss v

theorem Cone.equation (hu : Cone u T C a) (hT : 0 ≤ T) (hf : TwoGaussians f c C a A)
    (he : ∀ r ∈ Icc 0 T, ∀ v, u r v = next f T u r v) (ht : t ∈ Icc 0 T) (v : Velocity) :
    u t v = f v + (∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v) ∧
      bell (c * exp (-(pressure C a)*T)) (A + pressure C a*T) v ≤ u t v := by
  have hb := pressure_nonneg hu.amplitude a
  have hv := linearEnergy_pos v
  have hs := unclip (y := fun r => u r v) hT (hf.pos v) (mul_nonneg hb hv.le)
    (hu.interval (right_mem_Icc.mpr hT) v)
    (fun r hr => (he _ hr v).trans (next_eq _ _ hr v))
    (fun _ hr => hu.loss hr v) t ht
  refine ⟨hs.1, le_trans ?_ ((mul_le_mul_of_nonneg_right (hf.lower v)
    (exp_pos _).le).trans hs.2)⟩
  rw [bell,bell,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hf.lower_pos.le
  rw [exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hb hv.le)
  unfold linearEnergy at *
  linarith only [hh]

theorem Cone.bounds (hu : Cone u T C a) (hT : 0 ≤ T) (hf : TwoGaussians f c C a A)
    (he : ∀ r ∈ Icc 0 T, ∀ v, u r v = next f T u r v) (ht : t ∈ Icc 0 T) :
    TwoGaussians (u t) (c * exp (-(pressure C a)*T)) (C * exp 1)
      (a/2) (A + pressure C a*T) :=
  ⟨mul_pos hf.lower_pos (exp_pos _),mul_pos hf.upper_pos (exp_pos _),half_pos hu.decay,
    add_pos_of_pos_of_nonneg hf.exponent (mul_nonneg (pressure_nonneg hu.amplitude a) hT),
    fun v => (hu.equation hT hf he ht v).2,
    fun v => (hu.enlarged ht).upper v⟩

end FengWangKac.Boltzmann.HSE
