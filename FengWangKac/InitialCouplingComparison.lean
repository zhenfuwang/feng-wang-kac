import FengWangKac.InitialCouplingComparisonReaction

/-!
# Uniform comparison data for centered second differences

The Landau equation is evaluated at the two endpoints and the center.
The coupled frames account for both endpoint diffusion terms up to
quadratic errors. The center term is unchanged.
-/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac
open Bernstein InitialDifference

namespace InitialCoupling

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {t B K R C : ℝ} {x h : Velocity} {b : DiffusionFrame}

theorem trace_bound (hu : IsClassicalLandauSolution u σ) (ht : 0 < t) (hc : 0 < C)
    (ha : ∀ v p, landauQuadratic (u t) v p ≤ C / bracket v * ‖p‖^2) (x : Velocity) :
    frameTrace (σ t x) ≤ 3 * C := by
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, C := by
      refine sum_le_sum fun i _ => ?_
      rw [hu.factor t ht]
      refine (ha _ _).trans ?_
      simp only [EuclideanSpace.norm_single,norm_one,one_pow,mul_one]
      exact div_le_self hc.le (bracket_ge_one _)
    _ = _ := by simp

theorem residual_identity (hu : IsClassicalLandauSolution u σ) (ht : 0 < t)
    (x h : Velocity) (b : DiffusionFrame) :
    deriv (fun s => diff (u s) x h) t - coupled (u t) (σ t x) b x h =
      (frameLaplacian (σ t (x+h)) (u t) (x+h) -
        frameLaplacian (fun i => σ t x i + b i) (u t) (x+h)) +
      (frameLaplacian (σ t (x-h)) (u t) (x-h) -
        frameLaplacian (fun i => σ t x i - b i) (u t) (x-h)) +
      8 * π * diff (fun v => u t v ^ 2) x h := by
  have hd (z) := (hu.time t ht z).hasDerivAt
  have he := ((hd (x+h)).add (hd (x-h))).sub ((hd x).const_mul 2)
  simp only [Pi.add_def,Pi.sub_def] at he
  unfold diff coupled
  rw [he.deriv,hu.equation t ht,hu.equation t ht,hu.equation t ht]
  ring

theorem endpoint (hs : ContDiff ℝ ∞ (u t)) (hB : 0 < B)
    (hk : ∀ v, ‖v‖ ≤ R+1 → ‖fderiv ℝ (gradient (u t)) v‖ ≤ K)
    (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1)
    (he : ∀ e : ℝ, |e| = 1 → ∀ H : Velocity →L[ℝ] Velocity,
      |frameHessian (σ t (x + e • h)) H - frameHessian (fun i => σ t x i + e • b i) H| ≤
        B * ‖H‖ * ‖h‖ ^ 2) (e : ℝ) (hε : |e| = 1) :
    |frameLaplacian (σ t (x + e • h)) (u t) (x + e • h) -
      frameLaplacian (fun i => σ t x i + e • b i) (u t) (x + e • h)| ≤ B * K * ‖h‖ ^ 2 := by
  have hz : ‖x + e • h‖ ≤ R + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hx ?_)
    rwa [norm_smul,Real.norm_eq_abs,hε,one_mul]
  rw [laplacian_hessian hs,laplacian_hessian hs]
  exact (he e hε _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hk _ hz) hB.le) (sq_nonneg _))

end InitialCoupling

open InitialCoupling

theorem initial_comparison_data {l L G R K : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 < G)
    (hR : 0 < R) (hK : 0 < K) :
    ∃ D > (0:ℝ), ∀ {u σ}, IsClassicalLandauSolution u σ → ∀ t, 0 < t →
      ContDiff ℝ ∞ (u t) → GaussianProfile l L (u t) →
      (∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      (∀ v, ‖v‖ ≤ R+1 → ‖fderiv ℝ (gradient (u t)) v‖ ≤ K) →
      ∀ x h : Velocity, ‖x‖ ≤ R → ‖h‖ ≤ 1 → ComparisonData u D t x h := by
  obtain ⟨B,hB,hb⟩ := initial_coupling hl hL hG hR
  obtain ⟨C,hC,ha⟩ := landau_upper L l hL hl
  let J := 2 * L * K + 2 * (L * (G * (R+2))) ^ 2
  let D := 3 * C + B + (2 * B * K + 8 * π * J)
  have hJ : 0 < J := by unfold J; positivity
  have hc : 0 < 2 * B * K + 8 * π * J := by positivity
  refine ⟨D,by unfold D; positivity,?_⟩
  intro u σ hu t ht hs hp hg hk x h hx hh
  have htrace := trace_bound hu ht hC (ha _ (hu.nonneg t ht.le) hp.upper) x
  obtain ⟨b,hb',he⟩ := hb hs hp hg (hu.factor t ht) x h hx hh
  refine ⟨σ t x,b,htrace.trans (by unfold D; linarith only [hB,hc]),
    hb'.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith only [hC,hc]) (sq_nonneg _)),?_⟩
  have ht' := endpoint hs hB hk hx hh he
  have h₁ := ht' 1 (abs_one)
  have h₂ := ht' (-1) (by norm_num)
  simp only [one_smul] at h₁
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at h₂
  have h₃ : |8 * π * diff (fun v => u t v ^ 2) x h| ≤ 8 * π * (J * ‖h‖^2) := by
    rw [abs_mul,abs_of_pos (show 0 < 8 * π by positivity)]
    exact mul_le_mul_of_nonneg_left (reaction_bound hl hL hG hs hp hg hk hx hh) (by positivity)
  rw [residual_identity hu ht]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  unfold D
  linarith only [mul_nonneg (show 0 ≤ 3 * C + B by positivity) (sq_nonneg ‖h‖)]

end FengWangKac
