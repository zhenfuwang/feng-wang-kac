import FengWangKac.InitialDifferenceMaximum
import FengWangKac.InitialDifferenceRecover
import FengWangKac.InitialSharpDifference

/-! # Propagating the sharp initial bound by second differences -/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.InitialDifference
open InitialBernstein

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {D K R ε : ℝ}

theorem propagate (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hR : 0 < R) (hε : 0 < ε) (hK : 0 < K) (hD : 0 < D)
    (hb : ∀ t, 0 < t → t ≤ 1 → ∀ v, ‖v‖ ≤ R+1+1 →
      ‖fderiv ℝ (gradient (u t)) v‖ ≤ K)
    (hc : ∀ t, 0 < t → t ≤ 1 → ∀ x k : Velocity, ‖x‖ ≤ R+1 → ‖k‖ ≤ 1 →
      ComparisonData u D t x k) :
    ∃ δ > (0:ℝ), ∀ t, 0<t → t≤δ → ∀ v, ‖v‖ ≤ R → ∀ p : Velocity, ‖p‖ = 1 →
      |directionalSecond (u t) v p| ≤ (a.L₂+a.L₁^2) * bracket v ^ 2 * u 0 v + ε := by
  obtain ⟨r,hr,hinit⟩ := InitialSharp.initial_difference hi hR (half_pos hε)
  let ρ := min 1 r
  let B := K / ρ^2
  let M := curvatureBound a + ε/2
  let L := D + 6*B*D + (2*(M+1)+18*B)*D + 1
  have hρ : 0 < ρ := lt_min zero_lt_one hr
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hρ₂ : ρ ≤ r := min_le_right _ _
  have hB : 0 < B := by unfold B; positivity
  have hM : 0 < M := add_pos (curvatureBound_pos _) (half_pos hε)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min 1 (min 1 (ε/2)/L),by positivity,?_⟩
  intro T hT ht y hy p hp
  have ht₁ := (le_min_iff.mp ht).1
  have ht₂ := (le_div_iff₀' hL).mp (le_min_iff.mp ht).2
  obtain ⟨hLT,hLε⟩ := le_min_iff.mp ht₂
  let A := (a.L₂+a.L₁^2) * bracket y ^ 2 * u 0 y + ε/2
  have hA : 0 ≤ A := by
    have := a.hessian_pos
    have := hi.pos y
    unfold A
    positivity
  have hAM : A ≤ M := by
    have hb' := size_bound hi y
    rw [Real.norm_of_nonneg (hi.nonneg _)] at hb'
    unfold A M curvatureBound
    linarith only [mul_le_mul_of_nonneg_right hb'
      (add_nonneg a.hessian_pos.le (sq_nonneg a.L₁))]
  have hbig : D + 6*B*D + (2*(A+1)+18*B)*D < L := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hAM hD.le]
  have h₁ (x : Velocity) (hx : ‖x-y‖ ≤ ρ) : ‖x‖ ≤ R+1 := by
    linarith only [norm_sub_norm_le x y,hx,hy,hρ₁]
  have hd (t : ℝ) (ht : 0 < t) (x k : Velocity) :
      DifferentiableAt ℝ (fun s => diff (u s) x k) t :=
    ((h.time t ht (x+k)).add (h.time t ht (x-k))).sub ((h.time t ht x).const_mul 2)
  have h₂ (t : ℝ) (ht : t ∈ Ioc 0 T) (x k : Velocity)
      (hx : ‖x-y‖ ≤ ρ) (hk : ‖k‖ ≤ ρ) :
      |diff (u t) x k| ≤ B * ρ^2 * ‖k‖^2 := by
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hs ht.1
    rw [show B * ρ^2 = K from div_mul_cancel₀ K (by positivity)]
    refine InitialSharp.second_difference_bound (hf.differentiable (by simp)) x k
      (fun z _ => (Bernstein.smooth_gradient hf).differentiable (by simp) z) ?_
    intro z hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hb t ht.1 (ht.2.trans ht₁) z
      (by linarith only [norm_sub_norm_le z x,hz,hk,hρ₁,h₁ x hx])
  have h₃ (e : ℝ) (he : |e| = 1) : e * directionalSecond (u T) y p ≤ A+L*T := by
    refine recover (B := B) (Bernstein.smooth_space hs hT) hρ hp ?_
    exact compare_sign h.continuous h.space hd hA hB.le hL hT hLT hρ hρ₁ he hbig
      (fun x k hx hk => hinit y hy x k (hx.trans hρ₂) (hk.trans hρ₂)) h₂
      (fun t ht x k hx hk => hc t ht.1 (ht.2.trans ht₁) x k (h₁ x hx) (hk.trans hρ₁))
  refine le_trans (b := A+L*T) (abs_le.mpr ⟨?_,?_⟩) ?_
  · simpa using neg_le_neg (h₃ (-1) (by norm_num))
  · simpa using h₃ 1 (by norm_num)
  · unfold A
    linarith only [hLε]

end FengWangKac.InitialDifference
