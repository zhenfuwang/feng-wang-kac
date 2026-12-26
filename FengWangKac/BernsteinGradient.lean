import FengWangKac.BernsteinMaximum
import FengWangKac.BernsteinCutoff
import FengWangKac.LandauDerivativeBernsteinGaussian

/-!
# Removing the velocity truncation in Section 2.2

Fix a velocity before choosing the cutoff. Its weighted error is
independent of this choice, so the estimate is uniform in both variables.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac

theorem bernstein_gradient_bound_first (J : ℝ) (U : ℝ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ {a : InitialBounds}, a.L₁ = J →
      ∀ (f : ℝ → Velocity → ℝ) (σ : ℝ → Velocity → DiffusionFrame),
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      (∀ t, 0 ≤ t → BernsteinGaussianBounds U C c (f t)) →
      ContinuousOn (Function.uncurry (fun t => bernsteinPsi U (f t))) (Ici 0 ×ˢ univ) →
      (∀ t, 0 < t → ContDiff ℝ (1+1) (bernsteinPsi U (f t))) →
      (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => bernsteinPsi U (f s) v) t) →
      (∀ t, 0 < t → ∀ v, bernsteinOperator (σ t v) (logGradient (f t) v)
        (bernsteinY U (f t) v) (fun s => bernsteinPsi U (f s)) t v ≤
        frameQuadratic (σ t v) (logGradient (f t) v) / bernsteinY U (f t) v *
          (C + C * √(bernsteinPsi U (f t) v) - bernsteinPsi U (f t) v)) →
      ∀ t, 0 ≤ t → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨D,hD,hcut⟩ := exists_bernsteinCutoff hC hC
  let K := max (J ^ 2 / c) (max (1 * (4*C^2 + 4*C)) (4*D/c))
  have hK : 0 < K := lt_of_lt_of_le (show 0 < 4 * D / c by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨√C * √K, by positivity, ?_⟩
  intro a heq
  subst J
  intro f σ hi hsol hY hcont hsp htime hpde T hT v
  obtain ⟨χ,hs,hk,hr,hv,he⟩ := hcut v
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hpsi : χ v * bernsteinPsi U (f T) v ≤ K := by
    refine bernstein_localized_maximum (χ := fun _ => χ)
      (Ψ := fun t => bernsteinPsi U (f t)) (p := fun t => logGradient (f t))
      (Y := fun t => bernsteinY U (f t)) (σ := σ) (C := C) hc
      (by positivity : 0 ≤ a.L₁ ^ 2 / c) hT
      ((hs.continuous.comp continuous_snd).continuousOn.mul hcont)
      (fun t ht => ⟨hs, hsp t ht⟩) (fun t ht w => ⟨differentiableAt_const _, htime t ht w⟩)
      ⟨R, ?_⟩ ?_ (fun _ _ => hr) (fun t ht w => (hY t ht.1.le).one_le w)
      ?_ (fun t ht => hpde t ht.1) ?_ v
    · intro _ _ w hw
      by_contra hn
      have hm := hR (subset_tsupport χ (show w ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hw.not_ge hm
    · intro w
      refine (mul_le_mul_of_nonneg_left ((hY 0 le_rfl).psi_le_of_gradient hc w
        (hi.gradient_bound w)) (hr w).1).trans ?_
      exact mul_le_of_le_one_left (by positivity) (hr w).2
    · intro t ht w
      exact (hY t ht.1.le).elliptic w _ (hsol.factor t ht.1 w)
    · intro t ht w hw
      have hy := hY t ht.1.le
      obtain ⟨_,h1,h2⟩ := hy.frame w _ (hsol.factor t ht.1 w)
      simpa [bernsteinError] using he w (σ t w) (bernsteinY U (f t) w) hw h1 h2 (hy.upper w)
  rw [hv, one_mul] at hpsi
  exact (hY T hT).gradient_le_of_psi hC v hpsi

theorem bernstein_gradient_bound (a : InitialBounds) (U : ℝ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ (f : ℝ → Velocity → ℝ) (σ : ℝ → Velocity → DiffusionFrame),
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      (∀ t, 0 ≤ t → BernsteinGaussianBounds U C c (f t)) →
      ContinuousOn (Function.uncurry (fun t => bernsteinPsi U (f t))) (Ici 0 ×ˢ univ) →
      (∀ t, 0 < t → ContDiff ℝ (1+1) (bernsteinPsi U (f t))) →
      (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => bernsteinPsi U (f s) v) t) →
      (∀ t, 0 < t → ∀ v, bernsteinOperator (σ t v) (logGradient (f t) v)
        (bernsteinY U (f t) v) (fun s => bernsteinPsi U (f s)) t v ≤
        frameQuadratic (σ t v) (logGradient (f t) v) / bernsteinY U (f t) v *
          (C + C * √(bernsteinPsi U (f t) v) - bernsteinPsi U (f t) v)) →
      ∀ t, 0 ≤ t → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨G,hG,h⟩ := bernstein_gradient_bound_first a.L₁ U hC hc
  exact ⟨G,hG,h rfl⟩

end FengWangKac
