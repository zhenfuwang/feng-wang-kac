import FengWangKac.InitialBarrierAffine
import FengWangKac.FisherCeilingLocal

/-!
# A short-time density ceiling independent of initial derivatives

The comparison function grows linearly up to twice the initial
ceiling. An integrating factor absorbs the difference of reaction
terms. Its exponent may depend on the trajectory and cancels out.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.LocalLandauInputs

variable {u : ℝ → Velocity → ℝ} {a : InitialBounds} {L : ℝ}

theorem short_ceiling (h : LocalLandauInputs a u) (hL : 0 < L) (h₀ : a.L₀ ≤ L)
    (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1 / (64 * π * L)) (v : Velocity) :
    u t v ≤ 2*L := by
  obtain ⟨K,hK,α,hα,hg⟩ := h.local_gaussian_upper t ht
  obtain ⟨σ,hs⟩ := h.classical
  let B := 64 * π * L^2
  let k := 8 * π * (K + 2*L)
  let w := fun s : ℝ => exp (-k*s)
  let g := fun s => L+B*s
  have hk : 0 < k := by unfold k; positivity
  have hB : 0 < B := by unfold B; positivity
  have hw (s : ℝ) : 0 < w s := exp_pos _
  have hgp (s : ℝ) (ht : 0 ≤ s) : 0 < g s := by unfold g; positivity
  have hmax (s : ℝ) (hst : s ≤ t) : g s ≤ 2*L := by
    have hh := mul_le_mul_of_nonneg_left (hst.trans ht₁) hB.le
    have he : B * (1 / (64 * π * L)) = L := by unfold B; field_simp
    unfold g
    linarith only [hh,he]
  have dw (s : ℝ) : HasDerivAt w (w s * (-k)) s := by
    simpa [w] using ((hasDerivAt_id' s).const_mul (-k)).exp
  have dg (s : ℝ) : HasDerivAt g B s := by
    simpa [g] using ((hasDerivAt_id' s).const_mul B).const_add L
  have dt (s : ℝ) (hs' : 0 < s) (x : Velocity) :=
    (dw s).mul (hs.time s hs' x).hasDerivAt
  have hc : Continuous (fun z : ℝ × Velocity => w z.1) := by unfold w; fun_prop
  have hg' : Continuous (fun z : ℝ × Velocity => w z.1 * g z.1) := by unfold w g; fun_prop
  refine le_trans (b := g t) ?_ (hmax t le_rfl)
  apply le_of_mul_le_mul_left _ (hw t)
  refine parabolic_comparison_until (u := fun s x => w s * u s x)
    (f := fun s _ => w s * g s) σ
    ((hc.continuousOn.mul hs.continuous).sub hg'.continuousOn)
    (fun s hs' => contDiff_const.mul (h.space s hs')) (fun _ _ => contDiff_const)
    (fun s hs' x => (dt s hs' x).differentiableAt)
    (fun s _ _ => ((dw s).mul (dg s)).differentiableAt) ?_ ?_ ?_ t ht le_rfl v
  · intro x
    have h₁ := (le_abs_self _).trans ((h.initial.bounded x).trans h₀)
    simpa [w,g] using h₁
  · intro S _ hSt ε hε
    refine ⟨√(K / (L*α)),fun s hs' x hx => (sub_nonpos.mpr ?_).trans hε.le⟩
    refine mul_le_mul_of_nonneg_left ((hg s ⟨hs'.1,hs'.2.trans hSt⟩ x).trans ?_) (hw s).le
    refine le_trans (b := L) ?_ (le_add_of_nonneg_right (mul_nonneg hB.le hs'.1))
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h₁ := (div_le_iff₀ (by positivity : 0 < L*α)).mp (sqrt_le_iff.mp hx).2
    linarith only [h₁,hL,mul_le_mul_of_nonneg_left (add_one_le_exp (α * ‖x‖^2)) hL.le]
  · intro s hs' hst x hx
    have hg₁ := hgp s hs'.le
    have hu : g s < u s x := lt_of_mul_lt_mul_left hx (hw s).le
    have hub : u s x ≤ K := (hg s ⟨hs'.le,hst⟩ x).trans
      (mul_le_of_le_one_right hK.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))))
    have hc₁ : 8 * π * (u s x + g s) ≤ k :=
      mul_le_mul_of_nonneg_left (add_le_add hub (hmax s hst)) (by positivity)
    have hc₂ : 8 * π * g s ^ 2 < B := by
      unfold B
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg₁.le (hmax s hst) 2)
        pi_pos.le,mul_pos pi_pos (sq_pos_of_pos hL)]
    have h₁ := (dt s hs' x).deriv
    have h₂ := ((dw s).mul (dg s)).deriv
    simp only [Pi.mul_def] at h₁ h₂
    have hz : frameLaplacian (σ s x) (fun _ => w s * g s) x = 0 := by
      simp [frameLaplacian,directionalSecond]
    rw [h₁,h₂,hz,InitialBarrier.lap_scale (h.space s hs'),hs.equation s hs' x]
    linarith only [mul_lt_mul_of_pos_left hc₂ (hw s),
      mul_le_mul_of_nonneg_left hc₁ (mul_nonneg (hw s).le (sub_nonneg.mpr hu.le))]

end FengWangKac.LocalLandauInputs
