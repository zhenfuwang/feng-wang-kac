import FengWangKac.BernsteinPropagation

/-!
# The logarithmic gradient on a fixed finite time interval

Only the positivity and the density bound are global. Choosing the
Bernstein denominator explicitly makes it positive for all times.
The coefficient and cutoff estimates are used only up to the time
under consideration.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.LocalBernstein

/-- Preserve the precise normalization of the denominator so the global
bound by L guarantees its positivity after the chosen horizon. -/
private theorem fixed_denominator {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ,
      GaussianProfile l L f → Continuous f → BernsteinGaussianBounds (1 + log L) C c f := by
  obtain ⟨A, hA, a, ha, hcoeff⟩ := landau_anisotropic_of_gaussian hL hl
  let B := |1 + log L - log l| + L
  let R := L * (exp (l / 2) / (l / 2)) ^ 2
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  let C := max (max A B) (max (12 * A ^ 2 / a ^ 2 + 24 * π * R / a) (2 * A / a * √B))
  let c := min a (min 1 l)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : 0 < c := lt_min ha (lt_min zero_lt_one hl)
  refine ⟨C, hA.trans_le hAC, c, hc, ?_⟩
  intro f h hf
  have hq := hcoeff f (fun w => (h.pos w).le) h.mass h.upper
  have hy := h.bernstein_denominator hl hL hf
  refine ⟨hq.differentiable, fun v => (hy v).1, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hy v).2.1
  · intro v
    exact (hy v).2.2.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
  · intro v σ hσ
    have hv := bracket_pos v
    obtain ⟨h₁,h₂⟩ := hq.frame_bounds v σ hσ
    refine ⟨fun p => le_trans ?_ (h₁ p).1, fun p => (h₁ p).2.trans ?_, h₂.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hAC hv.le) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hAC (by positivity)) (sq_nonneg _)
  · intro v
    exact hq.bernstein_remainder v (h.pos v).le hB (hy v).1 (hy v).2.2 hR
      (h.bernstein_reaction_weight hl hL hf v)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {T l L : ℝ}

/-- The gradient constant uses the Gaussian envelopes only on [0,T]. -/
theorem gradient_bound (hi : InitialDensity a (f 0))
    (hsol : IsClassicalLandauSolution f σ)
    (hsm : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hgrad : ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ L)
    (hl : 0 < l) (hL : 0 < L)
    (hprof : ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t)) :
    ∃ G > (0:ℝ), ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨C,hC,c,hc,hg⟩ := fixed_denominator hl hL
  let U := 1 + log L
  have hp' := fun t (ht : 0 < t) => hp t ht.le
  have hY (t) (ht : 0 ≤ t) (ht' : t ≤ T) : BernsteinGaussianBounds U C c (f t) := by
    apply hg _ (hprof t ht ht')
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.continuous
    · exact (hsol.space t ht).continuous
  have hy (t) (ht : 0 ≤ t) (v) : 0 < bernsteinY U (f t) v := by
    unfold bernsteinY U
    linarith only [Real.log_le_log (hp t ht v) (hb t ht v)]
  have hψ := smooth_bernsteinPsi hsm hp' (fun t ht => hy t ht.le)
  have hcont := continuousOn_bernsteinPsi hsol.continuous hp hgrad hy
  have hsp (t) (ht : 0 < t) : ContDiff ℝ (1+1) (bernsteinPsi U (f t)) :=
    (Bernstein.smooth_space hψ ht).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  have htime (t) (ht : 0 < t) (v : Velocity) :
      DifferentiableAt ℝ (fun s => bernsteinPsi U (f s) v) t := by
    have hd : DifferentiableAt ℝ (fun s : ℝ => (s,v)) t := by fun_prop
    exact ((Bernstein.smooth_at hψ ht v).differentiableAt (by simp)).comp t hd
  obtain ⟨D,hD,hcut⟩ := exists_bernsteinCutoff hC hC
  let K := max (a.L₁ ^ 2 / c) (max (1 * (4*C^2 + 4*C)) (4*D/c))
  have hK : 0 < K := lt_of_lt_of_le (show 0 < 4 * D / c by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨√C * √K, by positivity, ?_⟩
  intro S hS hST v
  obtain ⟨χ,hs,hk,hr,hv,he⟩ := hcut v
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hpsi : χ v * bernsteinPsi U (f S) v ≤ K := by
    refine bernstein_localized_maximum (χ := fun _ => χ)
      (Ψ := fun t => bernsteinPsi U (f t)) (p := fun t => logGradient (f t))
      (Y := fun t => bernsteinY U (f t)) (σ := σ) (C := C) hc
      (by positivity : 0 ≤ a.L₁ ^ 2 / c) hS
      ((hs.continuous.comp continuous_snd).continuousOn.mul hcont)
      (fun t ht => ⟨hs, hsp t ht⟩) (fun t ht w => ⟨differentiableAt_const _, htime t ht w⟩)
      ⟨R, ?_⟩ ?_ (fun _ _ => hr) (fun t ht w => (hY t ht.1.le (ht.2.trans hST)).one_le w)
      ?_ (fun t ht => hsol.bernstein_inequality hsm hp' ht.1
        (hY t ht.1.le (ht.2.trans hST))) ?_ v
    · intro _ _ w hw
      by_contra hn
      have hm := hR (subset_tsupport χ (show w ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hw.not_ge hm
    · intro w
      refine (mul_le_mul_of_nonneg_left ((hY 0 le_rfl (hS.trans hST)).psi_le_of_gradient hc w
        (hi.gradient_bound w)) (hr w).1).trans ?_
      exact mul_le_of_le_one_left (by positivity) (hr w).2
    · intro t ht w
      exact (hY t ht.1.le (ht.2.trans hST)).elliptic w _ (hsol.factor t ht.1 w)
    · intro t ht w hw
      have hy := hY t ht.1.le (ht.2.trans hST)
      obtain ⟨_,h1,h2⟩ := hy.frame w _ (hsol.factor t ht.1 w)
      simpa [bernsteinError] using he w (σ t w) (bernsteinY U (f t) w) hw h1 h2 (hy.upper w)
  rw [hv, one_mul] at hpsi
  exact (hY S hS hST).gradient_le_of_psi hC v hpsi

end FengWangKac.LocalBernstein
