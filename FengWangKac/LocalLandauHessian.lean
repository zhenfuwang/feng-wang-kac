import FengWangKac.HigherPropagation

/-!
# The normalized Hessian on a fixed finite time interval

The coupled maximum principle compares the Hessian and score only
at times preceding the observation. Both coefficient and gradient
estimates can therefore be taken from the same finite horizon.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.LocalBernstein
open Higher

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {χ : Velocity → ℝ} {C D c G I T : ℝ}

private theorem coupled (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hscore : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hratio : ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hgrad : ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hinit : ∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hr : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → t ≤ T → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v ≤
        C * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v)
    (hlow : ∀ t, 0 < t → t ≤ T → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weightedScore u) t v ≤
        (-c * (hessianRatio (u t) v / bracket v ^ 4) + D) / bracket v)
    (hT : 0 ≤ T) (v : Velocity) (hv : χ v = 1) :
    hessianRatio (u T) v / bracket v ^ 4 ≤ max I (C + (C+1)/c * D) + (C+1)/c * G^2 := by
  let Z := weightedHessian χ u
  let V := weightedScore u
  let W := fun t x => hessianRatio (u t) x / bracket x ^ 4
  have h₂ := weightedCutoff_smooth 2 hχ
  have h₁ := weightedCutoff_smooth 1 (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul hratio
  have hw : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul (hscore.norm.pow 2)
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weightedHessian χ u from rfl, weightedHessian_eq]
    exact mul_le_of_le_one_left (div_nonneg (ratio_nonnegative _ _) (by positivity)) (hr x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weightedHessian_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  refine localized_estimate (Z := Z) (V := V) (W := W) σ (fun t => logGradient (u t))
    hT hC hc hI hz hw ?_ ?_ ⟨R,?_⟩ (fun x => (hle 0 x).trans (hinit x))
    (fun t ht x => weightedScore_range (hgrad t ht.1 ht.2 x)) (fun t _ => hle t)
    ?_ (fun t ht => hlow t ht.1 ht.2) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hg : ContDiff ℝ ∞ (bernsteinX (u t)) := Bernstein.smooth_space ((smooth_score hu hp).norm_sq ℝ) ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth hf (hp t ht))).of_le hh,
      (h₁.mul hg).of_le hh⟩
  · intro t ht x
    have dh : DifferentiableAt ℝ (fun s => hessianRatio (u s) x) t :=
      (square_time hu ht x).div ((h.time t ht x).pow 2) (pow_ne_zero _ (hp t ht x).ne')
    have di : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t := by fun_prop
    have dg : DifferentiableAt ℝ (fun s => bernsteinX (u s) x) t :=
      ((Bernstein.smooth_at ((smooth_score hu hp).norm_sq ℝ) ht x).differentiableAt (by simp)).comp t (f := fun s => (s,x)) di
    exact ⟨dh.const_mul _, dg.const_mul _⟩
  · intro t _ x hx
    have hzero : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z, weightedHessian_eq, hzero, zero_mul]
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hr x).1 fun heq => by
      simp only [Z, weightedHessian_eq, ← heq, zero_mul, lt_self_iff_false] at hpos
    exact htop t ht.1 ht.2 x hχx

theorem ratio_bound {l L : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hscore : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hratio : ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hi : ∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I)
    (hg : ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) :
    ∃ K > (0:ℝ), ∀ t, 0 ≤ t → t ≤ T → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨A,hA,c,hc,P,hP,hs⟩ := localized_score_of_gaussian hl hL hG
  obtain ⟨Q,hQ,hr⟩ := localized_hessian_of_gaussian hl hL hG
  obtain ⟨D,hD,hw,hcut⟩ := exists_weightedCutoff hA hG
  let C := Q + 9 * D 2
  let E := (P + 9 * D 1) * (G ^ 2 + 1) + c / 2 * G ^ 4
  let b := c / 4
  have hC : 0 < C := add_pos hQ (mul_pos (by norm_num) (hD 2))
  have hb : 0 < b := by unfold b; positivity
  have hE : 0 < E := by have := hD 1; unfold E; positivity
  let K := max I (C + (C+1)/b * E) + (C+1)/b * G^2
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : 0 < C + (C+1)/b * E) (le_max_right _ _)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro S hS hST v
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hlow (t) (ht : 0 < t) (htS : t ≤ S) := hs u σ h hu hp t ht
    (hg t ht.le (htS.trans hST)) (hgrad t ht.le (htS.trans hST))
  refine coupled (T := S) (D := E) h hu hp hscore hratio
    (fun t ht hts => hgrad t ht (hts.trans hST)) hC.le hb hI hi hχ hk hχb ?_ ?_ hS v hv
  · intro t ht htS x hx
    have he : 0 ≤ hessianEnergy (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos 2 hx).le he) zero_le_two
    exact (hr u σ h hu t ht (hg t ht.le (htS.trans hST))
      (hgrad t ht.le (htS.trans hST)) x χ A (D 2)
      hχ hx (hχb x).2 (hD 2).le (hχe 2) (hlow t ht htS x).1).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht htS x
    exact (hlow t ht htS x).2 (D 1) (hD 1).le (hw 1)

end FengWangKac.LocalBernstein
