import FengWangKac.LocalLandauFiniteShell
import FengWangKac.LocalLandauFinitePoint

/-!
# A finite-horizon density ceiling from a moment and Hardy's estimate

On a bounded cylinder maximize the density times the tenth power of
the distance to the lateral boundary. Halfway from a maximizing
velocity to the boundary the density is bounded by 1024 times the
maximizing value. The local gradient estimate on a slightly smaller
ball and the high-point lemma bound the weighted maximum. This works
even if the density has no a priori pointwise bound at infinity.
-/

noncomputable section
open MeasureTheory Set Real Metric
open scoped ContDiff

namespace FengWangKac.FiniteCeiling
open Moment

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {C c M I T : ℝ} {k : ℕ}

theorem ceiling (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ t, 0 < t → t ≤ T → Coefficients (u t) C c)
    (hI : 0 < I) (hF : ∀ t, 0 < t → t ≤ T → ∀ y, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * u t w) ∧
      (∫ w, (‖w-y‖ ^ 2)⁻¹ * u t w) ≤ I)
    (hk : 15 ≤ k) (hM : 0 < M) (hm : ∀ t, 0 < t → t ≤ T →
      Integrable (fun w => bracket w ^ k * u t w) ∧ (∫ w, bracket w ^ k * u t w) ≤ M) :
    ∃ P : ℝ, ∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ P := by
  obtain ⟨G,hG,hg⟩ := shell_gradient a hC hc
  obtain ⟨A,hA,hhp⟩ := high_point hG hM hI
  let P := max (max 1 a.L₀) A
  refine ⟨P * 8^10,?_⟩
  intro t ht htT v
  let R := 4 * bracket v
  have hR : 4 ≤ R := by unfold R; linarith only [bracket_ge_one v]
  have hR' : 0 < R := by linarith
  have hv : ‖v‖ ≤ R/2 := by unfold R; linarith [norm_le_bracket v,bracket_pos v]
  let F := fun z : ℝ × Velocity => u z.1 z.2 * (R - ‖z.2‖)^10
  let B := closedBall (0 : Velocity) R
  have hB (x) : x ∈ B ↔ ‖x‖ ≤ R := by simp [B]
  have htv : (t,v) ∈ Icc 0 T ×ˢ B := ⟨⟨ht,htT⟩,(hB v).mpr (by linarith)⟩
  have hcont : ContinuousOn F (Ici 0 ×ˢ univ) :=
    h.continuous.mul ((continuousOn_const.sub continuous_snd.norm.continuousOn).pow _)
  obtain ⟨⟨s,x⟩,⟨hst,hx⟩,hmax⟩ :=
    ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod (isCompact_closedBall (0 : Velocity) R)).exists_isMaxOn
      ⟨_,htv⟩ (hcont.mono fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  let E := R - ‖x‖
  let Q := u s x
  have hQ : 0 < Q := hp s hst.1 x
  have hmax' : u t v * (R/2)^10 ≤ Q * E^10 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hv] : R/2 ≤ R - ‖v‖) 10) (h.nonneg t ht v)).trans (hmax htv)
  have hE : 0 < E := by
    refine lt_of_le_of_ne (sub_nonneg.mpr ((hB x).mp hx)) ?_
    intro he
    have hz := (mul_pos (hp t ht v) (pow_pos (half_pos hR') 10)).trans_le hmax'
    rw [← he,zero_pow (by decide : (10:ℕ) ≠ 0),mul_zero] at hz
    exact lt_irrefl _ hz
  have hER : E ≤ R := sub_le_self _ (norm_nonneg _)
  let d := E / (4 * R)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < 4*R)).mpr (by linarith)
  have hdE : d * R = E / 4 := by unfold d; field_simp
  suffices hbd : Q * d^10 ≤ P by
    apply le_of_mul_le_mul_right _ (pow_pos (half_pos hR') 10)
    calc
      _ ≤ Q * E^10 := hmax'
      _ = Q * d^10 * 8^10 * (R/2)^10 := by unfold d; field_simp; norm_num
      _ ≤ _ := by gcongr
  have hsmall : Q ≤ P → Q * d^10 ≤ P := fun hq =>
    (mul_le_of_le_one_right hQ.le (pow_le_one₀ hd.le hd')).trans hq
  rcases hst.1.eq_or_lt with h₀ | h₀
  · change 0 = s at h₀
    subst s
    exact hsmall ((le_abs_self _).trans ((hi.bounded x).trans
      ((le_max_right _ _).trans (le_max_left _ _))))
  rcases le_or_gt Q 1 with hq | hq
  · exact hsmall (hq.trans ((le_max_left _ _).trans (le_max_left _ _)))
  let S := R - E/2
  have hS : 1 ≤ S := by unfold S; linarith
  have hSR : S ≤ R := sub_le_self _ (half_pos hE).le
  let K := 1024 * Q
  have hK : 1 ≤ K := by unfold K; linarith
  have hb (r) (hr : 0 ≤ r) (hrT : r ≤ T) (w : Velocity) (hw : ‖w‖ ≤ S) : u r w ≤ K := by
    have hgap : E/2 ≤ R - ‖w‖ := by unfold S at hw; linarith
    have hm' : u r w * (R - ‖w‖)^10 ≤ Q * E^10 :=
      hmax (show (r,w) ∈ Icc 0 T ×ˢ B from ⟨⟨hr,hrT⟩,(hB w).mpr (hw.trans hSR)⟩)
    apply le_of_mul_le_mul_right _ (pow_pos (half_pos hE) 10)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hE).le hgap 10)
      (h.nonneg r hr w)).trans (hm'.trans_eq ?_)
    unfold K
    ring
  have hgrad := hg K hK T S d hS hd hd' u σ hi h hs hh hp hb ha s h₀.le hst.2
  obtain ⟨hm₁, hm₂⟩ := hm s h₀ hst.2
  obtain ⟨hi₁, hi₂⟩ := hF s h₀ hst.2 x
  have hxk : K/1024 ≤ u s x := by unfold K Q; linarith
  have hpt : K * d^10 ≤ A := by
    refine hhp K hK d hd hd' _ (h.nonneg s h₀.le)
      ((h.space s h₀).differentiable (by simp)) hk hm₁ hm₂ x hxk ?_ hi₁ hi₂
    intro w hw
    apply hgrad
    have hnorm : ‖w‖ ≤ d + ‖x‖ := by
      rw [mem_closedBall,dist_eq_norm] at hw
      exact (norm_le_norm_sub_add _ _).trans (add_le_add hw le_rfl)
    have hds := mul_le_mul_of_nonneg_left hSR hd.le
    have hdr := le_mul_of_one_le_right hd.le (hS.trans hSR)
    dsimp only [S,E] at hds hdE ⊢
    linarith only [hds,hdE,hdr,hnorm]
  exact (mul_le_mul_of_nonneg_right (show Q ≤ K by unfold K; linarith)
    (by positivity : 0 ≤ d^10)).trans (hpt.trans (le_max_right _ _))

end FengWangKac.FiniteCeiling
