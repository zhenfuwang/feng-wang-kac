import FengWangKac.LocalLandauFiniteCutoff
import FengWangKac.FisherCylinder

/-!
# Local gradient bound up to an adjustable boundary layer

The derivative estimate on the interior scales as the reciprocal of
the fractional width of the layer. The argument uses a cylinder
maximum, so the ceiling is needed only on the larger ball.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.FiniteCeiling
open Moment Higher Bernstein FisherCeiling

variable {C c K : ℝ}

private theorem cutoff_bound (hC : 0 < C) :
    ∃ D > (0:ℝ), ∀ R H : ℝ, 1 ≤ R → 1 ≤ H → ∀ x S,
      0 < weightedCutoff 3 (shell R H) x →
      (∀ p, frameQuadratic S p ≤ C * ‖p‖ ^ 2) →
      let φ := weightedCutoff 3 (shell R H)
      |frameLaplacian S φ x + 2 * frameBilinear S 0 (gradient φ x)| +
        8 * (frameQuadratic S (gradient φ x) / φ x) ≤ D * H^2 / bracket x ^ 6 := by
  obtain ⟨M,hm,hr⟩ := shells
  let L := Cutoff.scale M 3
  have hl : 1 ≤ L := Cutoff.scale_ge_one hm 3
  let D := 3 * L * C
  have hd : 0 < D := by have := zero_lt_one.trans_le hl; unfold D; positivity
  refine ⟨9 * D,by positivity,?_⟩
  intro R H hR hH x S hx hs
  have hb := bracket_pos x
  have hm' := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (n := 2) hH)
  have hraw := (hr R H hR hH).all hm' (shell_smooth R H) 3
  have hle : Cutoff.scale (M * H ^ 2) 3 ≤ L * H^2 := by
    unfold L
    norm_num [Cutoff.scale]
    linarith only [one_le_pow₀ (n := 2) hH]
  have hnew : Cutoff.Bounds 3 (L * H ^ 2) (shell R H) :=
    ⟨hraw.range,fun v hv w => (hraw.square v hv w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hv.le) (sq_nonneg _)),
     fun v hv w => (hraw.hessian v hv w).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
  have h := hnew.estimate (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hH)) (mul_pos hC hb)
    (le_refl 0) x S 0 hx (by rw [mul_div_cancel_right₀ _ hb.ne']; exact hs) (by simp)
  have hh : Cutoff.cost (L * H^2) (C * bracket x) 0 = D * H^2 * bracket x := by
    unfold Cutoff.cost D
    ring
  rw [hh] at h
  dsimp only
  refine (add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0 : ℝ) ≤ 8))).trans ?_
  have hd' : D * H^2 * bracket x / bracket x ^ (2 * 3 + 3) ≤ D * H^2 * bracket x / bracket x ^ (2 * 3 + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (bracket_ge_one x) (by decide))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' (by norm_num : (0 : ℝ) ≤ 8))).trans_eq ?_
  norm_num
  field_simp
  ring

private theorem fisher_weight_le {χ : Velocity → ℝ} {x : Velocity} (hx : χ x ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) {j : ℕ} (hj : j ≤ 6) :
    weightedCutoff 3 χ x * X ≤ X / bracket x ^ j := by
  have h := bracket_pos x
  rw [weightedCutoff,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hX hx) (by positivity)).trans <|
    div_le_div_of_nonneg_left hX (by positivity)
    (pow_le_pow_right₀ (bracket_ge_one x) hj)

private theorem scale_bound {B I H : ℝ} (hc : 0 < c) (hi : 0 ≤ I) (hh : 1 ≤ H) :
    max I ((B*H^2+1)/(2*c) * (16*π)) + (B*H^2+1)/(2*c) ≤
      (max I ((B+1)/(2*c) * (16*π)) + (B+1)/(2*c)) * H^2 := by
  have he : (B*H^2+1)/(2*c) ≤ (B+1)/(2*c) * H^2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [one_le_pow₀ (n := 2) hh]) (by positivity)
  rw [add_mul]
  refine add_le_add (max_le ?_ ?_) he
  · exact (le_mul_of_one_le_right hi (one_le_pow₀ hh)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [mul_right_comm _ (16*π)]
    exact mul_le_mul_of_nonneg_right he (by positivity)

theorem shell_gradient (a : InitialBounds) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T R d : ℝ, 1 ≤ R → 0 < d → d ≤ 1 →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ w, 0 < u t w) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ R → u t v ≤ K) →
      (∀ t, 0 < t → t ≤ T → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ R - d*R →
        ‖gradient (u t) v‖ ≤ G * (1/d) * K * √K * bracket v ^ 3 := by
  obtain ⟨D,hD,hcut⟩ := cutoff_bound hC
  let B := mainError C c 1 + D
  let M := max ((a.L₀ * a.L₁)^2) ((B+1)/(2*c) * (16 * π)) + (B+1)/(2*c)
  have hB : 0 < B := by unfold B mainError; positivity
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    ((sq_nonneg _).trans (le_max_left _ _)) (by positivity)
  refine ⟨√M,by positivity,?_⟩
  intro K hK T R d hR hd hd' u σ hi h hs hh hp hu ha S hS hST v hvR
  let H := 1/d
  have hH : 1 ≤ H := (one_le_div hd).mpr hd'
  have hh' := zero_lt_one.trans_le hH
  have hR' := zero_lt_one.trans_le hR
  have hk := zero_lt_one.trans_le hK
  have hb : mainError C c K + D * H^2 ≤ B * H^2 * K := by
    have hm : mainError C c K + D * H^2 ≤ (mainError C c 1 + D * H^2) * K := by
      unfold mainError
      linarith only [le_mul_of_one_le_right
        (by positivity : 0 ≤ 3 * (C ^ 2 / c) + D * H^2) hK]
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ hk.le)
    unfold B
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right
      (by unfold mainError; positivity) (one_le_pow₀ hH)) le_rfl
  have hg := continuousOn_absolute_gradient h hi hp hh
  let χ := shell R H
  have hχ : ContDiff ℝ ∞ χ := shell_smooth R H
  have hr := shell_range R H
  have hv : χ v = 1 := shell_one hR' hd hvR
  have he := hcut R H hR hH
  have hu' (t) (ht : t ∈ Icc 0 S) (x : Velocity) (hx : x ∈ closedBall (0 : Velocity) R) :=
    hu t ht.1 (ht.2.trans hST) x (by simpa using hx)
  let φ := weightedCutoff 3 χ
  let Z := fun t x => φ x * gradientSquare (u t) x
  let W := fun t => effectiveGradient (u t)
  let V := fun t x => u t x * u t x
  have hφ : ContDiff ℝ ∞ φ := weightedCutoff_smooth 3 hχ
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul (hg.norm.pow 2)
  have hd : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) := h.continuous.mul h.continuous
  have hzm : Z S v ≤ M * H^2 * K ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (scale_bound (B := B) hc (sq_nonneg (a.L₀ * a.L₁)) hH) (by positivity))
    refine cylinder_bound (R := R) (Z := Z) (W := W) (V := V)
      σ hS hk (mul_pos hB (pow_pos hh' 2)) hc (sq_nonneg (a.L₀ * a.L₁)) hz hd ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ v (hvR.trans (sub_le_self _ (by positivity)))
    · intro t ht
      have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
      have hn : (1+1 : WithTop ℕ∞) ≤ ∞ :=
        WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
      exact ⟨(hφ.mul ((smooth_gradient hf).norm_sq ℝ)).of_le hn, (hf.mul hf).of_le hn⟩
    · intro t ht x
      have hg' : DifferentiableAt ℝ (fun s => gradientSquare (u s) x) t :=
        (time_gradient_diff hs ht x).hasDerivAt.norm_sq.differentiableAt
      exact ⟨hg'.const_mul _, (h.time t ht x).mul (h.time t ht x)⟩
    · intro t _ x hx
      have heq : χ x = 0 := shell_zero hR' hh' hx
      simp only [Z,φ,weightedCutoff,heq,zero_div,zero_mul]
    · intro x _
      have hx := bracket_pos x
      refine (fisher_weight_le (hr x).2 (sq_nonneg _) (j := 2) (by decide)).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg (a.L₀ * a.L₁))
        (one_le_pow₀ hK))
      rw [div_le_iff₀ (by positivity)]
      have hint (w) : u 0 w ≤ a.L₀ := (le_abs_self _).trans (hi.bounded w)
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hi.absolute_gradient_bound hint x) 2
    · intro t ht x hx
      exact ⟨mul_nonneg (h.nonneg t ht.1 x) (h.nonneg t ht.1 x), by
        rw [show V t x = u t x * u t x from rfl,← sq]
        exact pow_le_pow_left₀ (h.nonneg t ht.1 x) (hu' t ht x hx) _⟩
    · intro t _ x
      exact fisher_weight_le (hr x).2 (sq_nonneg _) (by decide)
    · intro t ht x hmem hx
      have hx' : 0 < χ x := lt_of_le_of_ne (hr x).1 fun hzero => by
        simp only [Z,φ,weightedCutoff,← hzero,zero_div,zero_mul,lt_self_iff_false] at hx
      have he' := he x (σ t x) (weightedCutoff_pos 3 hx') (fun p => by
        rw [h.factor t ht.1]
        exact (ha t ht.1 (ht.2.trans hST)).upper x p)
      have hn : 0 ≤ W t x :=
        div_nonneg (sq_nonneg _) (pow_nonneg (bracket_pos x).le _)
      have hl := localized_evolution h hs hc hk (mul_pos hD (pow_pos hh' 2)) ht.1 (ha t ht.1 (ht.2.trans hST)) x
        (hu' t ⟨ht.1.le,ht.2⟩ x hmem) hχ hx' (hr x).2 he'
      exact hl.trans (mul_le_mul_of_nonneg_right hb hn)
    · intro t ht x hx
      exact density_evolution h ht.1 (ha t ht.1 (ht.2.trans hST)) x (hu' t ⟨ht.1.le,ht.2⟩ x hx)
  have hbr := bracket_pos v
  change χ v / bracket v ^ 6 * ‖gradient (u S) v‖ ^ 2 ≤ M * H^2 * K ^ 3 at hzm
  rw [hv,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hzm
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, sq_sqrt hM.le, sq_sqrt hk.le, ← pow_mul]
  unfold H at hzm
  exact hzm.trans_eq (by ring)

end FengWangKac.FiniteCeiling
