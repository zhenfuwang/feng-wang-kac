import FengWangKac.LateFloorBall
import FengWangKac.LateFloorTransport
import FengWangKac.LocalLandauFiniteBarrier

/-!
# Uniform lower bound after a positive waiting time

Starting halfway through the waiting period, translate a ball of positive
density to an arbitrary target velocity. The damping along each path costs
an exponential in the fifth power of the target bracket. The constants
depend only on the initial Gaussian upper bound and the waiting time.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac
namespace LateFloor

variable {τ C c r : ℝ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

private theorem bubble_nonpos {k s : ℝ} {x y w : Velocity}
    (hr : 0 < r) (hx : r ≤ ‖x - center y w s‖) :
    bubble seed r k y w s x ≤ 0 := by
  unfold bubble
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos seed_pos (exp_pos _)).le
  rw [pow_succ]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (pow_le_pow_left₀ hr.le hx _))

private theorem bubble_init {s₀ : ℝ} {y : Velocity}
    (hs₀ : 0 < s₀) (hu : IsClassicalLandauSolution u σ)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : ∀ x, ‖x-y‖ ≤ r → seed ≤ u s₀ x)
    (k : ℝ) (w x : Velocity) :
    bubble seed r k y w 0 x ≤ u (s₀+0) x := by
  rw [add_zero]
  rcases le_total ‖x-y‖ r with hx|hx
  · simp only [bubble,center,mul_zero,exp_zero,mul_one,zero_smul,add_zero]
    apply le_trans _ (hb x hx)
    exact mul_le_of_le_one_right seed_pos.le
      (pow_le_one₀ (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx _))
        ((sub_le_self _ (sq_nonneg _)).trans (pow_le_one₀ hr.le hr')) )
  · refine (bubble_nonpos hr ?_).trans (hu.nonneg _ hs₀.le _)
    simpa only [center,zero_smul,add_zero]

private theorem bubble_tail (hr : 0 < r) (k : ℝ) (y w : Velocity)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ τ) {x : Velocity}
    (hx : r + ‖y‖ + τ*‖w‖ ≤ ‖x‖) :
    bubble seed r k y w s x ≤ 0 := by
  apply bubble_nonpos hr
  have hc : ‖center y w s‖ ≤ ‖y‖ + τ*‖w‖ := by
    refine (norm_add_le y (s • w)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))
  linarith only [norm_le_norm_sub_add x (center y w s),hc,hx]

theorem transport (hτ : 0 < τ) (hC : 0 < C) (hc : 0 < c) (hr : 0 < r)
    (hr' : r ≤ 1) :
    ∃ K > (0:ℝ), ∀ {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame},
      IsClassicalLandauSolution u σ → (∀ t, 0 ≤ t → Moment.Coefficients (u t) C c) →
      ∀ s₀, 0 < s₀ → ∀ y : Velocity, ‖y‖ ≤ 3 →
      (∀ x, ‖x-y‖ ≤ r → seed ≤ u s₀ x) →
      ∀ v : Velocity, seed * exp (-(K * bracket v^5)*τ) * (r^2)^3 ≤ u (s₀+τ) v := by
  obtain ⟨K,hK,hstrict⟩ := bubble_strict hτ hC hc hr hr'
  refine ⟨K,hK,?_⟩
  intro u σ hu hσ s₀ hs₀ y hy hb v
  let k := K * bracket v^5
  let w := speed τ y v
  have hcont : Continuous (Function.uncurry (bubble seed r k y w)) := by
    unfold Function.uncurry bubble center
    fun_prop
  have hcomp : ContinuousOn (fun p : ℝ × Velocity => u (s₀+p.1) p.2) (Ici 0 ×ˢ univ) := by
    exact hu.continuous.comp ((continuous_const.add continuous_fst).prodMk
      continuous_snd).continuousOn (fun _ hp => ⟨add_nonneg hs₀.le hp.1,mem_univ _⟩)
  have hdt (s : ℝ) (hs : 0 < s) (x : Velocity) :
      HasDerivAt (fun t => u (s₀+t) x) (deriv (fun t => u t x) (s₀+s)) s := by
    simpa only [Function.comp_def,mul_one] using
      ((hu.time (s₀+s) (by positivity) x).hasDerivAt.comp s ((hasDerivAt_id' s).const_add s₀))
  have he : bubble seed r k y w τ v ≤ u (s₀+τ) v := by
    refine parabolic_comparison_until (u := bubble seed r k y w) (f := fun t => u (s₀+t))
      (S := τ) (fun t => σ (s₀+t)) (hcont.continuousOn.sub hcomp)
      (fun t _ => bubble_space _ _ _ _ _ _) (fun t ht => hu.space _ (by positivity))
      (fun t _ x => (bubble_time _ _ _ _ _ t x).differentiableAt)
      (fun t ht x => (hdt t ht x).differentiableAt)
      (bubble_init hs₀ hu hr hr' hb k w) ?_ ?_ τ hτ.le le_rfl v
    · intro T _ hT ε hε
      exact ⟨r+‖y‖+τ*‖w‖,fun s hs x hx =>
        (sub_le_self _ (hu.nonneg _ (add_nonneg hs₀.le hs.1) _)).trans
          ((bubble_tail hr k y w hs.1 (hs.2.trans hT) hx).trans hε.le)⟩
    · intro s hs hst x hx
      have hp : 0 < s₀ + s := by positivity
      have h := hσ (s₀+s) hp.le
      rw [(hdt s hs x).deriv]
      refine lt_of_lt_of_le (sub_neg.mpr ?_) (sub_nonneg.mpr (hu.supersolution _ hp x))
      apply hstrict seed_pos y hy v s hs hst x (σ (s₀+s) x) _ _
        ((hu.nonneg _ hp.le x).trans_lt hx)
      · intro p
        rw [hu.factor _ hp]
        exact h.lower x p
      · intro p
        rw [hu.factor _ hp]
        exact h.upper x p
  simpa only [bubble,w,arrival hτ,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using he

end LateFloor

open LateFloor

theorem LocalLandauInputs.lower_after {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t, T ≤ t → ∀ v, exp (-B * bracket v ^ 5) ≤ u t v := by
  let τ := T/2
  have hτ : 0 < τ := half_pos hT
  obtain ⟨r,hr,hr',hb⟩ := positive_time_ball hL hτ
  obtain ⟨C,hC,c,hc,hσ⟩ := coefficients_of_initial_upper hL
  obtain ⟨K,hK,hk⟩ := transport hτ hC hc hr hr'
  refine ⟨K*τ + |log (seed*r^6)|,by positivity,?_⟩
  intro a ha u h t ht v
  have hs : τ ≤ t - τ := by unfold τ; linarith
  obtain ⟨y,hy,hy'⟩ := hb ha u h _ hs
  have hh := hk h.classical.choose_spec (hσ ha u h) _ (hτ.trans_le hs) y hy hy' v
  rw [sub_add_cancel] at hh
  apply le_trans _ hh
  rw [show seed * exp (-(K * bracket v^5)*τ) * (r^2)^3 =
      exp (log (seed*r^6) + -(K * bracket v^5)*τ) by
    rw [exp_add,exp_log (mul_pos seed_pos (by positivity))]
    ring]
  apply exp_le_exp.mpr
  linarith only [neg_le_abs (log (seed*r^6)),le_mul_of_one_le_right
    (abs_nonneg (log (seed*r^6))) (one_le_pow₀ (n:=5) (bracket_ge_one v))]

theorem LocalLandauInputs.lower_after_short {L : ℝ} (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t, 1/(128*π*L) ≤ t → ∀ v, exp (-B * bracket v ^ 5) ≤ u t v :=
  lower_after hL (by positivity)

end FengWangKac
