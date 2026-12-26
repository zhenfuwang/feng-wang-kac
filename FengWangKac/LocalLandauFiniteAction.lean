import FengWangKac.LocalLandauFiniteWeak
import FengWangKac.LocalLandauFiniteTest

/-!
# Differentiation of compact moment tests

An inverse-square bound controls the drift and the diffusion trace.
The derivative of a truncated moment of order n+1 is bounded by
the full moment of order n, uniformly in the cutoff radius.
-/

noncomputable section
open MeasureTheory Real Set
open Finset (sum_le_sum abs_sum_le_sum_abs mul_sum)
open scoped ContDiff InnerProductSpace

namespace FengWangKac.FiniteCeiling
open WeakTimeMass Bernstein

variable {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {f φ : Velocity → ℝ} {I t T : ℝ}

theorem compact_test (h : IsClassicalLandauSolution g σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hw : Data (g t) I) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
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

theorem Data.upper (hw : Data f I) (v p : Velocity) :
    landauQuadratic f v p ≤ (1 + I) * ‖p‖ ^ 2 :=
  FisherCoefficient.kernel hw.nonneg hw.mass v p (hw.hardy v).1 (hw.hardy v).2

theorem Data.action_estimate (hI : 0 < I) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ f : Velocity → ℝ, Data f I →
      ∀ v, ∀ S : Velocity → DiffusionFrame,
      (∀ p, frameQuadratic (S v) p = landauQuadratic f v p) →
      ‖action f (test (n+1) R) S v‖ ≤ C * bracket v ^ n := by
  obtain ⟨M,hm,h⟩ := test_derivatives (n+1)
  have hM := zero_lt_one.trans_le hm
  refine ⟨M * (3 * (1+I) + 12*I),by positivity,?_⟩
  intro R hr f hw v S hS
  have hv := bracket_pos v
  let φ := test (n+1) R
  have htr : frameTrace (S v) ≤ 3 * (1+I) := by
    rw [frameTrace_eq_sum_basis]
    calc
      _ ≤ ∑ _ : Fin 3, (1+I) := Finset.sum_le_sum fun i _ => by
        rw [hS]
        simpa using hw.upper v (EuclideanSpace.single i 1)
      _ = _ := by simp; ring
  have hd (p : Velocity) : |fderiv ℝ φ v p| ≤ M * bracket v ^ n * ‖p‖ ∧
      |directionalSecond φ v p| ≤ M * bracket v ^ n * ‖p‖ ^ 2 := by
    obtain ⟨h₁,h₂⟩ := h R hr v p
    rw [gradient_inner] at h₁
    constructor
    · apply le_of_mul_le_mul_left _ hv
      exact h₁.trans_eq (by rw [pow_succ (bracket v) n]; ring)
    · apply le_of_mul_le_mul_left _ hv
      exact h₂.trans_eq (by rw [pow_succ (bracket v) n]; ring)
  have hl : |frameLaplacian (S v) φ v| ≤ M * bracket v ^ n * (3*(1+I)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => (hd (S v i)).2)).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left htr (by positivity)
  have hb : |∑ j : Fin 3, fderiv ℝ φ v (WeakMass.axis j) * coulombMoment f v (WeakMass.axis j)| ≤
      3 * (M * bracket v ^ n * I) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, M * bracket v ^ n * I := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have he := hw.moment_bound v (WeakMass.axis i)
        rw [Real.norm_eq_abs] at he
        simpa [WeakMass.axis] using mul_le_mul (hd (WeakMass.axis i)).1 he
          (abs_nonneg _) (by positivity)
      _ = _ := by simp
  rw [Real.norm_eq_abs,action]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (add_le_add hl (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))).trans_eq
    (by ring)

theorem compact_continuous (h : IsClassicalLandauSolution g σ)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ v, φ v * g t v) (Icc 0 T) := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod hk.isCompact).exists_bound_of_continuousOn
    (h.continuous.mono fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  refine continuousOn_of_dominated (F := fun t v => φ v * g t v)
    (fun t ht => (hφ.mul (MomentGrowth.continuous_slice h ht.1)).aestronglyMeasurable)
    ?_ ((hφ.integrable_of_hasCompactSupport hk).norm.mul_const M) ?_
  · intro t ht
    filter_upwards with v
    rw [norm_mul]
    by_cases hv : φ v = 0
    · simp [hv]
    exact mul_le_mul_of_nonneg_left (hM (t,v) ⟨ht,subset_tsupport φ hv⟩) (norm_nonneg _)
  · filter_upwards with v
    exact continuousOn_const.mul (h.continuous.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht.1,mem_univ v⟩))

end FengWangKac.FiniteCeiling
