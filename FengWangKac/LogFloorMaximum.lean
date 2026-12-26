import FengWangKac.LogFloorEquation
import FengWangKac.BernsteinCutoff
import FengWangKac.BernsteinMaximum

/-!
# A bound for the gradient of the iterated logarithm

The factor Y in the cutoff error also occurs in the ellipticity
estimate. Cancellation of these two factors leaves a uniform constant.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac

private theorem scaled_cutoff_error {S : DiffusionFrame} {χ : Velocity → ℝ}
    {Y D t : ℝ} {v : Velocity} (hY : 1 ≤ Y) (hχ : 0 < χ v)
    (he : bracket v ^ 3 * (|frameLaplacian S χ v| +
      (2 + 4 * 1) * frameQuadratic S (gradient χ v) / χ v) ≤ D) :
    bracket v ^ 3 * bernsteinError S Y (fun _ => χ) t v ≤ D * Y := by
  simp only [bernsteinError,deriv_const',max_self,zero_add]
  have hq := frameQuadratic_nonneg S (gradient χ v)
  have hb := bracket_pos v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (zero_le_one.trans hY))
  rw [mul_assoc _ _ Y,add_mul _ _ Y,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hY)
    (div_le_div_of_nonneg_right ?_ hχ.le)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hY hq]

theorem double_log_maximum_first (J : ℝ) (U : ℝ) {C c R b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hR : 0 < R) (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ {a : InitialBounds}, a.L₁ = J →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, 0 < u t v) →
      (∀ t, 0 ≤ t → ∀ v, 2 ≤ bernsteinY U (u t) v) →
      (∀ v, b * bracket v ^ 2 ≤ bernsteinY U (u 0) v) →
      (∀ t, 0 < t → LandauAnisotropicBounds (u t) C c) →
      (∀ t, 0 < t → ∀ v, u t v * bracket v ^ 3 ≤ R) →
      ∀ T, 0 ≤ T → ∀ v, doubleLogScore U (u T) v ≤ K := by
  obtain ⟨D,hD,hcut⟩ := exists_bernsteinCutoff hC zero_lt_one
  let M := max (12 * C ^ 2 / c ^ 2 + 32 * π * R / c) (2 * C / c)
  let K := max (J ^ 2 / b) (max (1 * (4*M^2 + 4*M)) (4*D/c))
  have hK : 0 < K := lt_of_lt_of_le (show 0 < 4 * D / c by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,hK,?_⟩
  intro a heq
  subst J
  intro u σ hi h hs hscore hp hY h0 ha hw T hT v
  let Y := fun t => bernsteinY U (u t)
  let Ψ := fun t => doubleLogScore U (u t)
  have hy (t) (ht : 0 ≤ t) (x) : 0 < Y t x := zero_lt_two.trans_le (hY t ht x)
  have hp' (t) (ht : 0 < t) := hp t ht.le
  have hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioi 0 ×ˢ univ) :=
    ((smooth_score hs hp').norm_sq ℝ).div
      ((contDiffOn_const.sub (hs.log fun z hz => (hp' z.1 hz.1 z.2).ne')).pow 2)
      (fun z hz => pow_ne_zero _ (hy z.1 hz.1.le z.2).ne')
  have hΨc : ContinuousOn (Function.uncurry Ψ) (Ici 0 ×ˢ univ) :=
    (hscore.norm.pow 2).div
      ((continuousOn_const.sub (h.continuous.log fun z hz => (hp z.1 hz.1 z.2).ne')).pow 2)
      (fun z hz => pow_ne_zero _ (hy z.1 hz.1 z.2).ne')
  obtain ⟨χ,hχ,hk,hr,hv,he⟩ := hcut v
  obtain ⟨r,hr'⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hz : χ v * Ψ T v ≤ K := by
    refine bernstein_scaled_maximum (χ := fun _ => χ) (Ψ := Ψ) (Y := Y) (B := Y)
      (W := fun t x => Y t x / 2) (σ := σ) (p := fun t => logGradient (u t)) (C := M)
      hc (by positivity : 0 ≤ a.L₁ ^ 2 / b) hT
      ((hχ.continuous.comp continuous_snd).continuousOn.mul hΨc) ?_ ?_ ⟨r,?_⟩ ?_
      (fun _ _ => hr) (fun t ht x => one_le_two.trans (hY t ht.1.le x)) ?_
      (fun t ht => hy t ht.1.le) ?_ ?_ ?_ v
    · intro t ht
      exact ⟨hχ,(Bernstein.smooth_space hΨ ht).of_le
        (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))⟩
    · intro t ht x
      exact ⟨differentiableAt_const _,
        ((Bernstein.smooth_at hΨ ht x).differentiableAt (by simp)).comp t
          (f := fun s => (s,x)) (differentiableAt_id.prodMk (differentiableAt_const _))⟩
    · intro t _ x hx
      by_contra hn
      have hm := hr' (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hm
      exact hx.not_ge hm
    · intro x
      have hl : b * bracket x ^ 2 ≤ Y 0 x ^ 2 :=
        (h0 x).trans (le_self_pow₀ (one_le_two.trans (hY 0 le_rfl x)) (by decide))
      have hs' := pow_le_pow_left₀ (norm_nonneg _) (hi.gradient_bound x) 2
      have hpos := hy 0 le_rfl x
      refine (mul_le_of_le_one_left (show 0 ≤ Ψ 0 x from
        div_nonneg (sq_nonneg _) (sq_nonneg _)) (hr x).2).trans ?_
      change ‖logGradient (u 0) x‖ ^ 2 / Y 0 x ^ 2 ≤ _
      rw [div_le_div_iff₀ (by positivity) hb]
      linarith only [mul_le_mul_of_nonneg_right hs' hb.le,
        mul_le_mul_of_nonneg_left hl (sq_nonneg a.L₁)]
    · intro t ht x
      exact (one_le_div zero_lt_two).mpr (hY t ht.1.le x)
    · intro t ht x
      change c / bracket x ^ 3 * (Y t x * Y t x * (‖logGradient (u t) x‖ ^ 2 / Y t x ^ 2)) ≤ _
      rw [← sq,mul_div_cancel₀ _ (pow_ne_zero _ (hy t ht.1.le x).ne')]
      exact ((ha t ht.1).frame_bounds x _ (h.factor t ht.1 x)).1 _ |>.1
    · intro t ht
      exact h.doubleLogScore_inequality hs hp' ht.1 (hY t ht.1.le) (ha t ht.1) hR
        (hw t ht.1) (le_max_left _ _) (le_max_right _ _)
    · intro t ht x hx
      obtain ⟨h₁,h₂⟩ := (ha t ht.1).frame_bounds x _ (h.factor t ht.1 x)
      exact scaled_cutoff_error (one_le_two.trans (hY t ht.1.le x)) hx
        (he x _ 1 hx (fun p => (h₁ p).2) h₂ (by rw [one_mul]; exact one_le_pow₀ (bracket_ge_one x)))
  rwa [hv,one_mul] at hz

theorem double_log_maximum (a : InitialBounds) (U : ℝ) {C c R b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hR : 0 < R) (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, 0 < u t v) →
      (∀ t, 0 ≤ t → ∀ v, 2 ≤ bernsteinY U (u t) v) →
      (∀ v, b * bracket v ^ 2 ≤ bernsteinY U (u 0) v) →
      (∀ t, 0 < t → LandauAnisotropicBounds (u t) C c) →
      (∀ t, 0 < t → ∀ v, u t v * bracket v ^ 3 ≤ R) →
      ∀ T, 0 ≤ T → ∀ v, doubleLogScore U (u T) v ≤ K := by
  obtain ⟨K,hK,h⟩ := double_log_maximum_first a.L₁ U hC hc hR hb
  exact ⟨K,hK,h rfl⟩

end FengWangKac
