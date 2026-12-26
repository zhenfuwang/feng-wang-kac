import FengWangKac.MomentGrowthApproximation
import FengWangKac.MomentGrowthGaussian

/-!
# Time derivatives and bounds for compact approximations

Positive-time smoothness suffices for differentiation on compact sets.
The weak equation then transfers all spatial derivatives to the test,
and the cutoff estimate compares its integral to that of the full power.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.MomentGrowth

open WeakTimeMass

variable {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {f φ : Velocity → ℝ} {K A α B a t r M : ℝ} {n : ℕ}

theorem compact_test (h : IsClassicalLandauSolution g σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hw : FluxWeight (g t) B a) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    HasDerivAt (fun s => ∫ v, φ v * g s v) (∫ v, g t v * action (g t) φ (σ t) v) t := by
  let D (s : ℝ) (v : Velocity) := frameLaplacian (σ s v) (g s) v + 8 * π * g s v ^ 2
  have htD (s : ℝ) (hs' : 0 < s) (v : Velocity) :
      HasDerivAt (fun u => g u v) (D s v) s := by
    unfold D
    rw [← h.equation s hs' v]
    exact (h.time s hs' v).hasDerivAt
  have hcD : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ) := by
    have hd : ContinuousOn (fun z => fderiv ℝ (Function.uncurry g) z ((1 : ℝ),(0 : Velocity)))
        (Ioi 0 ×ˢ univ) :=
      (hs.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)).clm_apply
        continuousOn_const
    apply hd.congr
    rintro ⟨s,v⟩ hs'
    have hline : HasDerivAt (fun u => (u,v)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s v)
    have hg : DifferentiableAt ℝ (Function.uncurry g) (s,v) :=
      (hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hs')).differentiableAt (by simp)
    have hder := hg.hasFDerivAt.comp_hasDerivAt s hline
    exact (htD s hs'.1 v).unique hder
  have he := (compact_derivative (fun s h' => (h.space s h').continuous)
    hcD htD hφ.continuous hk ht).2
  unfold D at he
  rw [hw.weak_mass (spatial hs t ht) hφ hk (σ t) (h.factor t ht)] at he
  exact he

def slope (n : ℕ) (K : ℝ) := ((n:ℝ)+4) * bound n K

theorem slope_nonneg (n : ℕ) (K : ℝ) : 0 ≤ slope n K :=
  mul_nonneg (by positivity) (bound_nonneg n K)

theorem approx_integral_bound (h : Data n K f) (hα : 0 < α)
    (hu : ∀ v, f v ≤ A * exp (-α * ‖v‖ ^ 2)) (hr : 0 < r) (hM : 0 ≤ M)
    (S : Velocity → DiffusionFrame) (hS : ∀ v p, frameQuadratic (S v) p = landauQuadratic f v p)
    (he : ∀ v, |action f (approx n r) S v - action f (power (n+4)) S v| ≤
      M * r * bracket v ^ (n+4)) :
    (∫ v, f v * action f (approx n r) S v) ≤
      slope n K + M * r * ∫ v : Velocity, bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2)) := by
  obtain ⟨hi,hb⟩ := h.action_bound hS
  let G := fun v : Velocity => bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2))
  have hg : Integrable G := gaussian_power _ A hα
  by_cases hj : Integrable (fun v => f v * action f (approx n r) S v)
  · have hh : ‖∫ v, f v * action f (approx n r) S v - f v * action f (power (n+4)) S v‖ ≤
        M * r * ∫ v, G v := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun v => ?_)
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (h.nonneg v),Real.norm_eq_abs]
      have hv := bracket_pos v
      refine (mul_le_mul (hu v) (he v) (abs_nonneg _) ((h.nonneg v).trans (hu v))).trans_eq ?_
      unfold G
      ring
    rw [integral_sub hj hi,Real.norm_eq_abs] at hh
    change _ ≤ ((n:ℝ)+4) * bound n K + M * r * ∫ v, G v
    linarith only [hb,(abs_le.mp hh).2]
  · rw [integral_undef hj]
    exact add_nonneg (slope_nonneg _ _) (mul_nonneg (by positivity) (integral_nonneg fun v =>
      mul_nonneg (pow_pos (bracket_pos v) _).le ((h.nonneg v).trans (hu v))))

end FengWangKac.MomentGrowth
