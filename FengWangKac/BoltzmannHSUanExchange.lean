import FengWangKac.BoltzmannHSUanPairing

/-! # Transport of the localized inverse-square estimate through smoothing -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

theorem Smoothing.exchange (hg : Smoothing g K M) (ha : UnitTest ϕ) (hh : Density h)
    (hm : Measurable ψ) (hn : ∀ v, 0 ≤ ψ v) (hQ : ∀ v, 0 ≤ f v)
    (hs : ∀ᵐ w ∂volume, ∀ v, ψ v * g (w-v) ≤ f w * g (w-v))
    (hb : Expected volume (fun w => f w * (ϕ w * spread g h w)) R) :
    Expected volume (fun v => ψ v * (pull g ϕ v * h v)) R := by
  let P (p : Pair) := ψ p.2 * (ϕ p.1 * g (p.1-p.2) * h p.2)
  have hp : Measurable P :=
    (hm.comp measurable_snd).mul (((ha.meas.comp measurable_fst).mul
      (hg.smooth.continuous.measurable.comp (measurable_fst.sub measurable_snd))).mul
        (hh.measurable.comp measurable_snd))
  have hx (p) : 0 ≤ P p := mul_nonneg (hn _)
    (mul_nonneg (mul_nonneg (ha.range _).1 (hg.range _).1) (hh.nonneg _))
  have he : Expected (volume.prod volume) P R := by
    refine Temporal.joint hp hx hb ?_
    filter_upwards [hs] with w hw
    have hu : Expected volume (fun v => g (w-v)*h v) (spread g h w) :=
      ⟨(hg.spread_bound hh w).integrable,le_rfl⟩
    refine ((hu.scale (ha.range w).1).scale (hQ w)).mono
      (hp.comp measurable_prodMk_left) (fun _ => hx _) (fun v => ?_)
    have ht := mul_le_mul_of_nonneg_right (hw v) (mul_nonneg (ha.range w).1 (hh.nonneg v))
    unfold P
    dsimp only
    linarith only [ht]
  have hj (v) : (∫ w, P (w,v)) = ψ v * (pull g ϕ v * h v) := by
    simp only [P,integral_const_mul, integral_mul_const,pull]
  simp_rw [← hj]
  exact ⟨he.integrable.integral_prod_right,(integral_prod_symm _ he.integrable).symm.trans_le he.le⟩

theorem inverse_compare {u₀ : Velocity} (hv : δ ≤ ‖v-w‖) (hv' : ‖u₀-v‖ ≤ δ) (hu : u₀ ≠ w) :
    inverse (v-w) ≤ 4 * inverse (u₀-w) := by
  have he : ‖u₀-w‖ ≤ 2*‖v-w‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub u₀ v w]
  have ht : 0 < ‖u₀-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hz : 0 < ‖v-w‖ := by linarith
  rw [inverse,inverse,← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ ht.le he 2]

theorem low_condition (hh : Density h) (ha : UnitTest ϕ)
    (hi : InverseBound f K) (hd : 0 < δ)
    (he : ∀ y, ϕ y * spread (kernel n δ) h y ≤ f y) :
    Low (pull (kernel n δ) ϕ) h δ (4*K) := by
  have hg := smoothing_kernel n hd
  have hu := hg.unit ha
  refine ⟨hu.meas,hu.range,fun w => ?_⟩
  let U (y : Velocity) := 4*inverse (y-w)
  have hn (y) : 0 ≤ U y := mul_nonneg (by norm_num) (inverse_nn _)
  have hm : Measurable U :=
    measurable_const.mul (inverse_meas.comp (measurable_id.sub measurable_const))
  refine hg.exchange ha hh (((remote_meas _).comp (measurable_id.sub measurable_const)).mul
    (inverse_meas.comp (measurable_id.sub measurable_const))) (fun _ =>
      mul_nonneg (remote_nn _ _) (inverse_nn _)) hn ?_ ?_
  · have h₀ : ∀ᵐ y : Velocity ∂volume, y ≠ w := by rw [ae_iff]; simp
    filter_upwards [h₀] with y hy
    intro v
    rcases le_total δ ‖y-v‖ with h'|h'
    · rw [kernel_zero _ hd h',mul_zero,mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (hg.range _).1
    unfold remote
    split_ifs with hv
    · rw [one_mul]
      exact inverse_compare hv h' hy
    rw [zero_mul]
    exact hn _
  refine ((hi w).scale (by norm_num : (0:ℝ) ≤ 4)).mono
    (hm.mul (ha.meas.mul (hg.spread_meas hh.measurable)))
    (fun y => mul_nonneg (hn _) (mul_nonneg (ha.range _).1 (hg.spread_range hh _).1)) ?_
  intro y
  rw [← mul_assoc 4]
  exact mul_le_mul_of_nonneg_left (he y) (hn y)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
