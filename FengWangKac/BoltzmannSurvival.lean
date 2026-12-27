import FengWangKac.BoltzmannSphereLoss

/-! # Short-time Gaussian lower bound by integrating the loss estimate backwards -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

theorem survival {y J : ℝ → ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (he : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0:ℝ)..t, J s)
    (hl : ∀ t ∈ Icc 0 T, -J t ≤ K * y t) :
    y 0 * exp (-K*T) ≤ y T := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  by_cases hJ : IntervalIntegrable J volume 0 T
  · have hi : IntervalIntegrable (fun t => J (T-t)) volume 0 T := by
      simpa using (hJ.comp_sub_left T).symm
    have hm (r : ℝ) (hr : r ∈ Icc 0 T) : T-r ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
    have hh (r : ℝ) (hr : r ∈ Icc 0 T) :
        y (T-r) ≤ y T + ∫ s in (0:ℝ)..r, -J (T-s) := by
      have ht := hm r hr
      have h₀ : IntervalIntegrable J volume 0 (T-r) :=
        hJ.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
      rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left J,
        sub_zero,← intervalIntegral.integral_interval_sub_left hJ h₀,he T (right_mem_Icc.mpr hT),
        he (T-r) ht]
      exact le_of_eq (by ring)
    have h := integral_gronwall (y := fun t => y (T-t)) (g := fun t => -J (T-t)) hT hK
      hi.neg (fun r hr => hy _ (hm r hr)) hh
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hl _ (hm r (Ioc_subset_Icc_self hr)))
    simpa using h
  have h := he T (right_mem_Icc.mpr hT)
  rw [intervalIntegral.integral_undef hJ,add_zero] at h
  rw [h]
  exact le_mul_of_one_le_right (hy _ (left_mem_Icc.mpr hT)) (Real.one_le_exp (mul_nonneg hK hT))

def shortFloor (c E : ℝ) := c * exp (-(1+√E))

theorem shortFloor_pos (hc : 0 < c) (E : ℝ) : 0 < shortFloor c E := mul_pos hc (exp_pos _)

theorem short_floor (hc : 0 < c) (ht : t ∈ Icc 0 1) (v : Velocity)
    (hi : bell c A v ≤ u 0 v) (hk : ∀ r ∈ Icc 0 t, KineticBound (u r) E)
    (he : ∀ r ∈ Icc 0 t, u r v = u 0 v + ∫ s in (0:ℝ)..r, Q (full hardSphere 1) (u s) (u s) v) :
    bell (shortFloor c E) (A+1) v ≤ u t v := by
  have hK : 0 ≤ ‖v‖ + √E := by positivity
  have h := survival (y := fun r => u r v)
    (J := fun r => Q (full hardSphere 1) (u r) (u r) v) ht.1 hK
    (fun r hr => (hk r hr).nonneg v) he (fun r hr => (hk r hr).loss_bound v)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans h)
  rw [bell,shortFloor,bell,mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [exp_le_exp]
  nlinarith [sq_nonneg (‖v‖-1),mul_le_of_le_one_right hK ht.2]

end FengWangKac.Boltzmann
