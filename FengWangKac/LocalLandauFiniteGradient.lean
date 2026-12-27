import FengWangKac.BernsteinPropagation
import FengWangKac.InitialControl
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A finite-interval logarithmic gradient estimate

The Bernstein denominator may fail to stay positive after the chosen
horizon. A smooth positive continuation agrees with the original
denominator whenever the latter is at least one half. At each point
used in the comparison this agreement holds on a neighborhood.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology

namespace FengWangKac.LocalBernstein

private def safe (x : ℝ) := x + (1+x^2) * smoothTransition (1-2*x)

private theorem safe_pos (x : ℝ) : 0 < safe x := by
  unfold safe
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothTransition.one_of_one_le (by linarith)]
    nlinarith [sq_nonneg (x+1/2)]
  · exact add_pos_of_pos_of_nonneg hx (mul_nonneg (by positivity) (smoothTransition.nonneg _))

private theorem safe_smooth : ContDiff ℝ ∞ safe := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => smoothTransition (1 - 2*x)) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact contDiff_id.add ((by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1+x^2)).mul hs)

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {T l L : ℝ}

private def aux (U : ℝ) (g : Velocity → ℝ) (v : Velocity) :=
  ‖logGradient g v‖ ^ 2 / safe (bernsteinY U g v)

private theorem aux_eq {U : ℝ} {g : Velocity → ℝ} {v : Velocity}
    (hy : 1/2 ≤ bernsteinY U g v) : aux U g v = bernsteinPsi U g v := by
  rw [aux,safe,smoothTransition.zero_of_nonpos (by linarith),mul_zero,add_zero,bernsteinPsi]

private theorem aux_operator {t U : ℝ} (ht : 0 < t)
    (hy : ∀ v, 1 ≤ bernsteinY U (f t) v) (hp : ∀ v, 0 < f t v)
    (h : IsClassicalLandauSolution f σ) (S : DiffusionFrame) (p v : Velocity) (y : ℝ) :
    bernsteinOperator S p y (fun s => aux U (f s)) t v =
      bernsteinOperator S p y (fun s => bernsteinPsi U (f s)) t v := by
  have he : aux U (f t) = bernsteinPsi U (f t) :=
    funext fun w => aux_eq ((by norm_num : (1:ℝ)/2 ≤ 1).trans (hy w))
  have hc : ContinuousAt (fun s => bernsteinY U (f s) v) t :=
    continuousAt_const.sub ((h.time t ht v).continuousAt.log (hp v).ne')
  have hnear : (fun s => aux U (f s) v) =ᶠ[𝓝 t] (fun s => bernsteinPsi U (f s) v) := by
    have hh : 1/2 < bernsteinY U (f t) v := lt_of_lt_of_le (by norm_num) (hy v)
    filter_upwards [hc.eventually (Ioi_mem_nhds hh)] with s hs
    exact aux_eq (le_of_lt hs)
  simp only [bernsteinOperator]
  rw [hnear.deriv_eq,he]

/-- The gradient constant uses the Gaussian envelopes only on [0,T]. -/
theorem uniform_gradient_control (a : InitialBounds) (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0:ℝ), ∀ T f σ, InitialControl a (f 0) →
      IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, 0 < f t v) →
      (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t)) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨U,C,hC,c,hc,hg⟩ := bernstein_gaussian_estimates hl hL
  obtain ⟨D,hD,hcut⟩ := exists_bernsteinCutoff hC hC
  let K := max (a.L₁ ^ 2 / c) (max (1 * (4*C^2 + 4*C)) (4*D/c))
  have hK : 0 < K := lt_of_lt_of_le (show 0 < 4 * D / c by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨√C * √K, by positivity, ?_⟩
  intro T f σ hi hsol hsm hgrad hp hprof
  have hp' := fun t (ht : 0 < t) => hp t ht.le
  have hY (t) (ht : 0 ≤ t) (ht' : t ≤ T) : BernsteinGaussianBounds U C c (f t) := by
    apply hg _ (hprof t ht ht')
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.continuous
    · exact (hsol.space t ht).continuous
  have heq (t) (ht : 0 ≤ t) (ht' : t ≤ T) : aux U (f t) = bernsteinPsi U (f t) :=
    funext fun w => aux_eq ((by norm_num : (1:ℝ)/2 ≤ 1).trans ((hY t ht ht').one_le w))
  have hys : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => bernsteinY U (f z.1) z.2) (Ioi 0 ×ˢ univ) :=
    contDiffOn_const.sub (hsm.log fun z hz => (hp' z.1 hz.1 z.2).ne')
  have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => aux U (f z.1) z.2) (Ioi 0 ×ˢ univ) :=
    ((smooth_score hsm hp').norm_sq ℝ).div (safe_smooth.comp_contDiffOn hys)
      (fun z _ => (safe_pos _).ne')
  have hyc : ContinuousOn (fun z : ℝ × Velocity => bernsteinY U (f z.1) z.2) (Ici 0 ×ˢ univ) :=
    continuousOn_const.sub (hsol.continuous.log fun z hz => (hp z.1 hz.1 z.2).ne')
  have hcont : ContinuousOn (Function.uncurry (fun t => aux U (f t))) (Ici 0 ×ˢ univ) :=
    (hgrad.norm.pow 2).div (safe_smooth.continuous.comp_continuousOn hyc)
      (fun z _ => (safe_pos _).ne')
  have hsp (t) (ht : 0 < t) : ContDiff ℝ (1+1) (aux U (f t)) :=
    (Bernstein.smooth_space hψ ht).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  have htime (t) (ht : 0 < t) (v : Velocity) :
      DifferentiableAt ℝ (fun s => aux U (f s) v) t := by
    have hd : DifferentiableAt ℝ (fun s : ℝ => (s,v)) t := by fun_prop
    exact ((Bernstein.smooth_at hψ ht v).differentiableAt (by simp)).comp t hd
  intro S hS hST v
  obtain ⟨χ,hs,hk,hr,hv,he⟩ := hcut v
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hpsi : χ v * aux U (f S) v ≤ K := by
    refine bernstein_localized_maximum (χ := fun _ => χ)
      (Ψ := fun t => aux U (f t)) (p := fun t => logGradient (f t))
      (Y := fun t => bernsteinY U (f t)) (σ := σ) (C := C) hc
      (by positivity : 0 ≤ a.L₁ ^ 2 / c) hS
      ((hs.continuous.comp continuous_snd).continuousOn.mul hcont)
      (fun t ht => ⟨hs, hsp t ht⟩) (fun t ht w => ⟨differentiableAt_const _, htime t ht w⟩)
      ⟨R, ?_⟩ ?_ (fun _ _ => hr) (fun t ht w => (hY t ht.1.le (ht.2.trans hST)).one_le w)
      ?_ ?_ ?_ v
    · intro _ _ w hw
      by_contra hn
      have hm := hR (subset_tsupport χ (show w ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hw.not_ge hm
    · intro w
      dsimp only
      rw [heq 0 le_rfl (hS.trans hST)]
      refine (mul_le_mul_of_nonneg_left ((hY 0 le_rfl (hS.trans hST)).psi_le_of_gradient hc w
        (hi.gradient_bound w)) (hr w).1).trans ?_
      exact mul_le_of_le_one_left (by positivity) (hr w).2
    · intro t ht w
      dsimp only
      rw [heq t ht.1.le (ht.2.trans hST)]
      exact (hY t ht.1.le (ht.2.trans hST)).elliptic w _ (hsol.factor t ht.1 w)
    · intro t ht w
      have hyt := hY t ht.1.le (ht.2.trans hST)
      dsimp only
      rw [aux_operator ht.1 hyt.one_le (hp t ht.1.le) hsol, heq t ht.1.le (ht.2.trans hST)]
      exact hsol.bernstein_inequality hsm hp' ht.1 hyt w
    · intro t ht w hw
      have hy := hY t ht.1.le (ht.2.trans hST)
      obtain ⟨_,h1,h2⟩ := hy.frame w _ (hsol.factor t ht.1 w)
      simpa [bernsteinError] using he w (σ t w) (bernsteinY U (f t) w) hw h1 h2 (hy.upper w)
  rw [hv, one_mul, heq S hS hST] at hpsi
  exact (hY S hS hST).gradient_le_of_psi hC v hpsi

theorem finite_gradient_bound (hi : InitialDensity a (f 0))
    (hsol : IsClassicalLandauSolution f σ)
    (hsm : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hgrad : ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hl : 0 < l) (hL : 0 < L)
    (hprof : ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t)) :
    ∃ G > (0:ℝ), ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨G,hG,hg⟩ := uniform_gradient_control a hl hL
  exact ⟨G,hG,hg T f σ hi.control hsol hsm hgrad hp hprof⟩

end FengWangKac.LocalBernstein
