import FengWangKac.MomentGradient
import FengWangKac.PreliminaryCylinder

/-!
# Bernstein estimates assuming continuity of the ordinary gradient

The Bernstein cutoff is supported well inside the ball of radius
three times the chosen radius. Only the values on this larger ball
enter the ceiling K, and the gradient is controlled on the inner ball.
The cylinder argument uses only first-order continuity at time zero.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.FisherCeiling
open Moment Higher Bernstein

variable {C c K : ℝ}

private theorem cutoff_bound (hC : 0 < C) :
    ∃ D > (0:ℝ), ∀ R : ℝ, 1 ≤ R → ∀ x S,
      0 < weightedCutoff 3 (bernsteinCutoff R) x →
      (∀ p, frameQuadratic S p ≤ C * ‖p‖ ^ 2) →
      let φ := weightedCutoff 3 (bernsteinCutoff R)
      |frameLaplacian S φ x + 2 * frameBilinear S 0 (gradient φ x)| +
        8 * (frameQuadratic S (gradient φ x) / φ x) ≤ D / bracket x ^ 6 := by
  obtain ⟨M,hm,hr⟩ := Cutoff.radial
  let L := Cutoff.scale M 3
  have hl : 1 ≤ L := Cutoff.scale_ge_one hm 3
  let D := 3 * L * C
  have hd : 0 < D := by have := zero_lt_one.trans_le hl; unfold D; positivity
  refine ⟨9 * D,by positivity,?_⟩
  intro R hR x S hx hs
  have hb := bracket_pos x
  have h := ((hr R hR).all hm (bernsteinCutoff_smooth R) 3).estimate hl (mul_pos hC hb)
    (le_refl 0) x S 0 hx (by rw [mul_div_cancel_right₀ _ hb.ne']; exact hs) (by simp)
  have hh : Cutoff.cost L (C * bracket x) 0 = D * bracket x := by
    unfold Cutoff.cost D
    ring
  rw [hh] at h
  dsimp only
  refine (add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0 : ℝ) ≤ 8))).trans ?_
  have hd' : D * bracket x / bracket x ^ (2 * 3 + 3) ≤ D * bracket x / bracket x ^ (2 * 3 + 1) :=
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

theorem local_gradient_from (τ I : ℝ) (hτ : 0 ≤ τ) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T R : ℝ, 1 ≤ R →
      ∀ u σ, (τ ≤ 0 → ∀ x, ‖gradient (u 0) x‖ ≤ I * bracket x) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ 3 * R → u t v ≤ K) →
      (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, τ ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ R →
        ‖gradient (u t) v‖ ≤ G * K * √K * bracket v ^ 3 := by
  obtain ⟨D,hD,hcut⟩ := cutoff_bound hC
  let B := mainError C c 1 + D
  let M := cylinderConstant B c (I^2) τ
  have hB : 0 < B := by unfold B mainError; positivity
  have hM : 0 < M := cylinderConstant_pos hB hc (sq_nonneg I) τ
  refine ⟨√M,by positivity,?_⟩
  intro K hK T R hR u σ hi h hs hh hu ha S hS hST v hvR
  have hR' := zero_lt_one.trans_le hR
  have hk := zero_lt_one.trans_le hK
  have hb : mainError C c K + D ≤ B * K := by
    unfold B mainError
    linarith only [le_mul_of_one_le_right
      (by positivity : 0 ≤ 3 * (C ^ 2 / c) + D) hK]
  let χ := bernsteinCutoff R
  have hχ : ContDiff ℝ ∞ χ := bernsteinCutoff_smooth R
  have hr := bernsteinCutoff_range R
  have hv : χ v = 1 := bernsteinCutoff_one hR' hvR
  have he := hcut R hR
  have hu' (t) (ht : t ∈ Icc 0 S) (x : Velocity) (hx : x ∈ closedBall (0 : Velocity) (3*R)) :=
    hu t ht.1 (ht.2.trans hST) x (by simpa using hx)
  let φ := weightedCutoff 3 χ
  let Z := fun t x => φ x * gradientSquare (u t) x
  let W := fun t => effectiveGradient (u t)
  let V := fun t x => u t x * u t x
  have hφ : ContDiff ℝ ∞ φ := weightedCutoff_smooth 3 hχ
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul (hh.norm.pow 2)
  have hd : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) := h.continuous.mul h.continuous
  have hzm : Z S v ≤ M * K ^ 3 := by
    refine cylinder_from (R := 3 * R) (Z := Z) (W := W) (V := V)
      σ (hτ.trans hS) hK hB hc (sq_nonneg I) hS hz hd ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ v (by linarith)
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
      have heq : χ x = 0 := by
        by_contra hn
        have hm := bernsteinCutoff_support hR' (show x ∈ Function.support χ from hn)
        rw [mem_closedBall,dist_zero_right] at hm
        linarith only [hm,hx,hR']
      simp only [Z,φ,weightedCutoff,heq,zero_div,zero_mul]
    · intro ht₀ x _
      have hx := bracket_pos x
      refine (fisher_weight_le (hr x).2 (sq_nonneg _) (j := 2) (by decide)).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg I)
        (one_le_pow₀ hK))
      rw [div_le_iff₀ (by positivity)]
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hi ht₀ x) 2
    · exact fun _ _ _ => div_nonneg (sq_nonneg _) (pow_nonneg (bracket_pos _).le _)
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
        exact (ha t ht.1).upper x p)
      have hn : 0 ≤ W t x :=
        div_nonneg (sq_nonneg _) (pow_nonneg (bracket_pos x).le _)
      have hl := localized_evolution h hs hc hk hD ht.1 (ha t ht.1) x
        (hu' t ⟨ht.1.le,ht.2⟩ x hmem) hχ hx' (hr x).2 he'
      exact hl.trans (mul_le_mul_of_nonneg_right hb hn)
    · intro t ht x hx
      exact density_evolution h ht.1 (ha t ht.1) x (hu' t ⟨ht.1.le,ht.2⟩ x hx)
  have hbr := bracket_pos v
  change χ v / bracket v ^ 6 * ‖gradient (u S) v‖ ^ 2 ≤ M * K ^ 3 at hzm
  rw [hv,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hzm
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, sq_sqrt hM.le, sq_sqrt hk.le, ← pow_mul]
  exact hzm.trans_eq (by ring)

/-- A sixth-degree ceiling on the density gives a twelfth-degree ceiling
on the gradient. The larger ball costs only a numerical factor. -/
theorem weighted_gradient_from (τ I : ℝ) (hτ : 0 ≤ τ) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ U : ℝ, 1 ≤ U → ∀ T : ℝ,
      ∀ u σ, (τ ≤ 0 → ∀ x, ‖gradient (u 0) x‖ ≤ I * bracket x) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ U * bracket v ^ 6) →
      (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, τ ≤ t → t ≤ T → ∀ v,
        ‖gradient (u t) v‖ ≤ G * U * √U * bracket v ^ 12 := by
  obtain ⟨G,hG,hg⟩ := local_gradient_from τ I hτ hC hc
  refine ⟨G * 4 ^ 9, by positivity, ?_⟩
  intro U hU T u σ hi h hs hh hu ha t ht htT v
  have hv := bracket_pos v
  let K := U * (4 * bracket v) ^ 6
  have h4 : 1 ≤ 4 * bracket v := by linarith [bracket_ge_one v]
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ h4)
  have hb (s) (hs' : 0 ≤ s) (hsT : s ≤ T) (w : Velocity) (hw : ‖w‖ ≤ 3 * bracket v) :
      u s w ≤ K := by
    have hw' : bracket w ≤ 4 * bracket v := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [bracket_sq w]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2,
        one_le_pow₀ (n := 2) (bracket_ge_one v)]
    exact (hu s hs' hsT w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos _).le hw' _) (zero_le_one.trans hU))
  refine (hg K hK T _ (bracket_ge_one v) u σ hi h hs hh hb ha t ht htT v
    (norm_le_bracket v)).trans_eq ?_
  have hu0 := zero_le_one.trans hU
  have hsqrt : √K = √U * (4 * bracket v) ^ 3 := by
    rw [show K = U * ((4 * bracket v)^3)^2 by unfold K; ring,
      Real.sqrt_mul hu0, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  unfold K
  ring

theorem local_gradient_score (a : InitialBounds) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T R : ℝ, 1 ≤ R →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ 3 * R → u t v ≤ K) →
      (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖v‖ ≤ R →
        ‖gradient (u t) v‖ ≤ G * K * √K * bracket v ^ 3 := by
  obtain ⟨G,hG,hg⟩ := local_gradient_from 0 (a.L₀ * a.L₁) le_rfl hC hc
  refine ⟨G,hG,?_⟩
  intro K hK T R hR u σ hi
  exact hg K hK T R hR u σ (fun _ => hi.absolute_gradient_bound
    (fun w => (le_abs_self _).trans (hi.bounded w)))

theorem weighted_gradient_score (a : InitialBounds) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ U : ℝ, 1 ≤ U → ∀ T : ℝ,
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ U * bracket v ^ 6) →
      (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v,
        ‖gradient (u t) v‖ ≤ G * U * √U * bracket v ^ 12 := by
  obtain ⟨G,hG,hg⟩ := weighted_gradient_from 0 (a.L₀ * a.L₁) le_rfl hC hc
  refine ⟨G,hG,?_⟩
  intro K hK T u σ hi
  exact hg K hK T u σ (fun _ => hi.absolute_gradient_bound
    (fun w => (le_abs_self _).trans (hi.bounded w)))

end FengWangKac.FisherCeiling

namespace FengWangKac
open Moment

variable {C c : ℝ}

/-- A single constant works for every time horizon and every ceiling
K at least one. The coefficient bounds are fixed before choosing K. -/
theorem fisher_gradient_estimate_from (τ I : ℝ) (hτ : 0 ≤ τ) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T : ℝ, ∀ u σ, (τ ≤ 0 → ∀ x, ‖gradient (u 0) x‖ ≤ I * bracket x) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ K) → (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, τ ≤ t → t ≤ T → ∀ v, ‖gradient (u t) v‖ ≤ G * K * √K * bracket v ^ 3 := by
  obtain ⟨G,hG,hg⟩ := FisherCeiling.local_gradient_from τ I hτ hC hc
  refine ⟨G,hG,?_⟩
  intro K hK T u σ hi h hs hh hu ha t ht htT v
  exact hg K hK T (bracket v) (bracket_ge_one v) u σ hi h hs hh
    (fun t ht htT w _ => hu t ht htT w) ha t ht htT v (norm_le_bracket v)

theorem fisher_gradient_estimate_score (a : InitialBounds) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T : ℝ, ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ K) → (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖gradient (u t) v‖ ≤ G * K * √K * bracket v ^ 3 := by
  obtain ⟨G,hG,hg⟩ := fisher_gradient_estimate_from 0 (a.L₀ * a.L₁) le_rfl hC hc
  refine ⟨G,hG,?_⟩
  intro K hK T u σ hi
  exact hg K hK T u σ (fun _ => hi.absolute_gradient_bound
    (fun w => (le_abs_self _).trans (hi.bounded w)))

end FengWangKac
