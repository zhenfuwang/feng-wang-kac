import FengWangKac.BoltzmannHSEwLimits

/-! # Left secants of the weighted Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}
open Approximation
variable {ψ : Velocity → ℝ} {m : ℕ} {seq seq' : ℕ → Velocity → ℝ}

theorem backward (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Ico 0 t) (ht : t ≤ T) (v : Velocity) :
    ‖sixth v * |error b γ (u t) (u s) (t-s)⁻¹ v|‖ ≤
      2 * (sixth v * bell (fluxConstant L C a b) (a/2/2) v) := by
  unfold sixth
  rw [mul_assoc _ _ |error b γ (u t) (u s) (t-s)⁻¹ v|,norm_mul,
    Real.norm_of_nonneg (weight_pos v).le]
  exact (mul_le_mul_of_nonneg_left (backward_bound hu hb hγ hs ht v)
    (weight_pos v).le).trans_eq (by ring)

theorem residual_time (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun s => residual b γ (u t) (u s) (t-s)⁻¹) (𝓝[<] t) (𝓝 0) := by
  have ha := hu.initial.bounds.decay
  have hm := sixth_bell (half_pos (half_pos ha)) (fluxConstant L C a b)
  have he : Tendsto
      (fun s => ∫ v, sixth v * |error b γ (u t) (u s) (t-s)⁻¹ v|)
      (𝓝[<] t) (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hm.const_mul 2)
      (ae_of_all _ fun v => ?_)
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact (residual_int (hu.slice t (Ioc_subset_Icc_self ht))
        (hu.slice s ⟨hs.1.le,hs.2.le.trans ht.2⟩) hb hγ _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ae_of_all _ (backward hu hb hγ ⟨hs.1.le,hs.2⟩ ht.2)
    have he := ((backward_limit hu hb hγ ht v).sub_const
      (softQ b γ (u t) v)).abs.const_mul (sixth v)
    rw [sub_self,abs_zero,mul_zero] at he
    exact he
  rw [integral_zero] at he
  exact he

theorem WorkBound.comparison (hw : WorkBound b γ ν₀ K m)
    (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (ht : t ∈ Ioc 0 T) {J : ℝ → ℝ} (hj : HasDerivAt J d t)
    (hm : ∀ᶠ s in 𝓝[<] t, J t - J s ≤ info (u t) - info (u s)) :
    d ≤ charge K m (u t) := by
  have he := (residual_time hu hb.folded hγ ht).const_mul (scale (4*L))
  have hr := he.const_add (charge K m (u t))
  rw [mul_zero,add_zero] at hr
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hj).1 hr
  filter_upwards [Ico_mem_nhdsLT ht.1,hm] with s hs h
  have hp := (inv_pos.mpr (sub_pos.mpr hs.2)).le
  have hi := hw.inequality (hu.slice t (Ioc_subset_Icc_self ht))
    (hu.slice s ⟨hs.1,hs.2.le.trans ht.2⟩) hb hγ hp
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub,← inv_mul_eq_div]
  exact (mul_le_mul_of_nonneg_left h hp).trans hi

end FengWangKac.Boltzmann.Fisher.Weighted
