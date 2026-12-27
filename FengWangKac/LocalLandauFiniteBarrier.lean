import FengWangKac.LocalLandauProfile

/-!
# Gaussian barriers on bounded time intervals

The comparison principle requires the differential inequality and
the bound at infinity only up to the chosen horizon. This lets the
diffusion coefficient depend on a density bound on that interval.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac

variable {S : ℝ}

theorem parabolic_comparison_until {u f : ℝ → Velocity → ℝ}
    (σ : ℝ → Velocity → DiffusionFrame)
    (hc : ContinuousOn (fun p : ℝ × Velocity => u p.1 p.2 - f p.1 p.2) (Ici 0 ×ˢ univ))
    (hu : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (u t))
    (hf : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (f t))
    (htu : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => u s v) t)
    (htf : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => f s v) t)
    (hinit : ∀ v, u 0 v ≤ f 0 v)
    (htail : ∀ T : ℝ, 0 ≤ T → T ≤ S → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → u t v - f t v ≤ ε)
    (hpde : ∀ t : ℝ, 0 < t → t ≤ S → ∀ v, f t v < u t v →
      deriv (fun s => u s v) t - frameLaplacian (σ t v) (u t) v <
      deriv (fun s => f s v) t - frameLaplacian (σ t v) (f t) v) :
    ∀ T : ℝ, 0 ≤ T → T ≤ S → ∀ v, u T v ≤ f T v := by
  intro T hT hTS v
  by_contra! hv
  obtain ⟨R, hR⟩ := htail T hT hTS _ (sub_pos.mpr hv)
  let B := Metric.closedBall (0 : Velocity) (max R ‖v‖)
  have hvB : v ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Velocity) (max R ‖v‖))
  have htv : (T, v) ∈ Icc 0 T ×ˢ B := ⟨⟨hT, le_rfl⟩, hvB⟩
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, hm⟩ := hcompact.exists_isMaxOn ⟨_, htv⟩
    (hc.mono fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have hgap : u T v - f T v ≤ u t x - f t x := hm htv
  have hpos := (sub_pos.mpr hv).trans_le hgap
  have ht₀ : 0 < t := by
    rcases ht.1.eq_or_lt with hz | hp
    · change 0 = t at hz
      subst t
      exact (not_le.mpr hpos (sub_nonpos.mpr (hinit x))).elim
    · exact hp
  have hmx (w : Velocity) : u t w - f t w ≤ u t x - f t x := by
    by_cases hw : w ∈ B
    · exact hm (show (t, w) ∈ Icc 0 T ×ˢ B from ⟨ht, hw⟩)
    · unfold B at hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (hR t ht w ((le_max_left _ _).trans (le_of_not_ge hw))).trans hgap
  have hmt : 0 ≤ deriv (fun s => u s x - f s x) t := by
    refine time_nonneg_at_max ht₀ ((htu t ht₀ x).sub (htf t ht₀ x)) ?_
    intro s hs
    exact hm (show (s, x) ∈ Icc 0 T ×ˢ B from ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩)
  rw [deriv_fun_sub (htu t ht₀ x) (htf t ht₀ x)] at hmt
  have hspace := frameLaplacian_le_at_max (hu t ht₀) (hf t ht₀) hmx (σ t x)
  linarith only [hspace, hmt, hpde t ht₀ (ht.2.trans hTS) x (sub_pos.mp hpos)]

private theorem gaussianBarrier_until {f : ℝ → Velocity → ℝ}
    (σ : ℝ → Velocity → DiffusionFrame) {d b κ : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hf : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (f t))
    (htf : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => f s v) t)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ v, 0 ≤ f t v)
    (hinit : ∀ v, d * exp (-b * ‖v‖ ^ 2) ≤ f 0 v)
    (hsup : ∀ t : ℝ, 0 < t → ∀ v,
      frameLaplacian (σ t v) (f t) v ≤ deriv (fun s => f s v) t)
    (hstrict : ∀ t : ℝ, 0 < t → t ≤ S → ∀ v, f t v < gaussianBarrier d b κ t v →
      -κ < 4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v)) :
    ∀ T : ℝ, 0 ≤ T → T ≤ S → ∀ v, gaussianBarrier d b κ T v ≤ f T v := by
  have hcont : Continuous (Function.uncurry (gaussianBarrier d b κ)) := by
    unfold Function.uncurry gaussianBarrier
    fun_prop
  refine parabolic_comparison_until σ (hcont.continuousOn.sub hc) ?_ hf
    (fun t _ v => (gaussianBarrier_time d b κ t v).differentiableAt) htf ?_ ?_ ?_
  · intro t _
    unfold gaussianBarrier
    exact contDiff_const.mul
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp
  · simpa only [gaussianBarrier, mul_zero, sub_zero] using hinit
  · intro T _ _ ε hε
    exact ⟨√(d / ε / b), fun t ht v hv =>
      (sub_le_self _ (hpos t ht.1 v)).trans (gaussianBarrier_tail hb hκ hε ht.1 hv)⟩
  · intro t ht hts v hlt
    rw [(gaussianBarrier_time d b κ t v).deriv, frameLaplacian_gaussianBarrier]
    exact lt_of_lt_of_le (sub_neg.mpr (mul_lt_mul_of_pos_left (hstrict t ht hts v hlt)
      (gaussianBarrier_pos hd b κ t v))) (sub_nonneg.mpr (hsup t ht v))

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {C : ℝ}

/-- A trace bound suffices for the decaying Gaussian subsolution. -/
theorem IsClassicalLandauSolution.finite_lower_control
    (h : IsClassicalLandauSolution u σ) (hi : InitialControl a (u 0)) (hC : 0 < C)
    (hu : ∀ t, 0 < t → t ≤ S → ∀ v p, landauQuadratic (u t) v p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → t ≤ S → ∀ v, gaussianBarrier
      (exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)) (2 * a.L₁)
      (2 * (2 * a.L₁) * (3 * C) + 1) t v ≤ u t v := by
  have hb := mul_pos zero_lt_two a.gradient_pos
  refine gaussianBarrier_until σ (exp_pos _) hb (by positivity) h.continuous h.space
    h.time h.nonneg hi.gaussian_lower h.supersolution ?_
  intro t ht hts v _
  have htr : frameTrace (σ t v) ≤ 3 * C := by
    rw [frameTrace_eq_sum_basis]
    calc
      _ ≤ ∑ _ : Fin 3, C := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h.factor t ht]
        simpa only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] using
          hu t ht hts v (EuclideanSpace.single i 1)
      _ = _ := by simp
  have hq : 0 ≤ frameQuadratic (σ t v) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left htr (mul_pos zero_lt_two hb).le,
    mul_nonneg (by positivity : 0 ≤ 4 * (2 * a.L₁) ^ 2) hq]

theorem IsClassicalLandauSolution.finite_lower_until
    (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0)) (hC : 0 < C)
    (hu : ∀ t, 0 < t → t ≤ S → ∀ v p, landauQuadratic (u t) v p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → t ≤ S → ∀ v, gaussianBarrier
      (exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)) (2 * a.L₁)
      (2 * (2 * a.L₁) * (3 * C) + 1) t v ≤ u t v :=
  IsClassicalLandauSolution.finite_lower_control h hi.control hC hu

end FengWangKac
