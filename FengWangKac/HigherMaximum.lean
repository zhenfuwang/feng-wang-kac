import FengWangKac.BernsteinQuotient

/-!
# Closing the higher derivative estimates by the maximum principle

Only the highest derivative is cut off. The preceding derivative is
bounded globally. If the sum exceeds the stated threshold, it attains
its maximum in the compact region where the top term is positive.
This avoids requiring a global maximum of the preceding derivative.
-/

noncomputable section
open Real Set Filter
open Finset (sum_add_distrib mul_sum)
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Higher

private theorem score_at_maximum {Z V : ℝ → Velocity → ℝ} {t : ℝ} {x : Velocity}
    (A : ℝ) (S : DiffusionFrame) (p : Velocity) (ht : 0 < t)
    (hz : ContDiff ℝ (1+1) (Z t)) (hv : ContDiff ℝ (1+1) (V t))
    (dz : DifferentiableAt ℝ (fun s => Z s x) t)
    (dv : DifferentiableAt ℝ (fun s => V s x) t)
    (hx : ∀ y, Z t y + A * V t y ≤ Z t x + A * V t x)
    (hs : ∀ s ∈ Icc 0 t, Z s x + A * V s x ≤ Z t x + A * V t x) :
    0 ≤ scoreOperator S p Z t x + A * scoreOperator S p V t x := by
  have htime := time_nonneg_at_max ht (dz.add (dv.const_mul A)) hs
  rw [deriv_add dz (dv.const_mul A), deriv_const_mul A dv] at htime
  have hspace := frameLaplacian_le_at_max hz (f := fun y => -A * V t y)
    (contDiff_const.mul hv) (v := x) (fun y => by simpa using hx y) S
  have hc : ContDiff ℝ (1+1) (fun _ : Velocity => -A) := contDiff_const
  have h0 : gradient (fun _ : Velocity => -A) x = 0 := by simp [gradient]
  have hl : frameLaplacian S (fun _ => -A) x = 0 := by simp [frameLaplacian,directionalSecond]
  rw [frameLaplacian_mul hc hv, h0, hl, show frameBilinear S 0 (gradient (V t) x) = 0 by
    simp [frameBilinear]] at hspace
  have hd := hz.differentiable (by simp) x
  have he := hv.differentiable (by simp) x
  have hm : IsLocalMax (fun y => Z t y + A * V t y) x := Eventually.of_forall hx
  have hg : gradient (fun y => Z t y + A * V t y) x = 0 := by
    rw [gradient, hm.fderiv_eq_zero, map_zero]
  have hlin : gradient (Z t) x + A • gradient (V t) x = 0 := by
    rw [← hg]
    simp only [gradient, fderiv_fun_add hd (he.const_mul A),
      fderiv_const_mul he, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]
  have hb : frameBilinear S p (gradient (Z t) x) + A * frameBilinear S p (gradient (V t) x) = 0 := by
    have hzero : frameBilinear S p (gradient (Z t) x + A • gradient (V t) x) = 0 := by
      rw [hlin]; simp [frameBilinear]
    simpa only [frameBilinear, inner_add_left, real_inner_smul_left, mul_add, sum_add_distrib,
      mul_sum, mul_left_comm _ A] using hzero
  unfold scoreOperator
  linarith only [hspace, htime, hb]

private theorem absorb_at_maximum {Z W A C D c r : ℝ} (hr : 0 < r)
    (ha : A * c = C + 1)
    (hz : Z ≤ W) (ht : 0 ≤ (C * (W + 1)) / r + A * ((-c * W + D) / r)) :
    Z ≤ C + A * D := by
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hr, zero_mul] at ht
  linarith only [ht, hz, congrArg (fun a => a * W) ha]

/-- The upper estimate for the localized highest derivative Z and the
dissipative estimate for V close with multiplier (C+1)/c. The error in
the first inequality may involve the uncut quantity W. -/
theorem localized_estimate_scaled {r : Velocity → ℝ} (hr : ∀ v, 0 < r v) {Z V W : ℝ → Velocity → ℝ} {T C c D B I : ℝ}
    (σ : ℝ → Velocity → DiffusionFrame) (p : ℝ → Velocity → Velocity)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∃ R, ∀ t ∈ Icc 0 T, ∀ v, R < ‖v‖ → Z t v = 0)
    (hinit : ∀ v, Z 0 v ≤ I)
    (hb : ∀ t ∈ Icc 0 T, ∀ v, V t v ∈ Icc 0 B)
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v, 0 < Z t v →
      scoreOperator (σ t v) (p t v) Z t v ≤ C * (W t v + 1) / r v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v,
      scoreOperator (σ t v) (p t v) V t v ≤ (-c * W t v + D) / r v)
    (v : Velocity) :
    Z T v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B := by
  let A := (C+1)/c
  let M := max I (C + A*D)
  have ha : 0 < A := by unfold A; positivity
  have hi : I ≤ M := le_max_left _ _
  have hd : C + A*D ≤ M := le_max_right _ _
  let F := fun z : ℝ × Velocity => Z z.1 z.2 + A * V z.1 z.2
  have hf : ContinuousOn F (Ici 0 ×ˢ univ) := hz.add (continuousOn_const.mul hv)
  by_contra! h
  have hh : M + A * B < F (T,v) :=
    h.trans_le (le_add_of_nonneg_right (mul_nonneg ha.le (hb T ⟨hT,le_rfl⟩ v).1))
  obtain ⟨R,hR⟩ := hsupp
  let K := Metric.closedBall (0 : Velocity) (max R ‖v‖)
  have hk : v ∈ K := by
    unfold K
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_max_right _ _
  have hTv : (T,v) ∈ Icc 0 T ×ˢ K := ⟨⟨hT,le_rfl⟩,hk⟩
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Velocity) (max R ‖v‖))
  obtain ⟨⟨t,x⟩, ⟨ht,hx⟩,hm⟩ := hcompact.exists_isMaxOn ⟨_,hTv⟩
    (hf.mono fun _ h => ⟨h.1.1,mem_univ _⟩)
  have hp : M + A * B < Z t x + A * V t x := hh.trans_le (hm hTv)
  have hbig : M < Z t x := by
    linarith only [hp,mul_le_mul_of_nonneg_left (hb t ht x).2 ha.le]
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun he => by
    change 0 = t at he
    subst t
    exact hbig.not_ge ((hinit x).trans hi))
  have ht' : t ∈ Ioc 0 T := ⟨ht₀,ht.2⟩
  obtain ⟨dz,dv⟩ := htime t ht₀ x
  have hm' : 0 ≤ scoreOperator (σ t x) (p t x) Z t x +
      A * scoreOperator (σ t x) (p t x) V t x := by
    apply score_at_maximum A _ _ ht₀ (hspace t ht₀).1 (hspace t ht₀).2 dz dv
    · intro y
      by_cases hy : y ∈ K
      · exact hm (show (t,y) ∈ Icc 0 T ×ˢ K from ⟨ht,hy⟩)
      unfold K at hy
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
      rw [hR t ht y ((le_max_left _ _).trans_lt hy)]
      exact (add_le_add (hI.trans hi)
        (mul_le_mul_of_nonneg_left (hb t ht y).2 ha.le)).trans hp.le
    · intro s hs
      exact hm (show (s,x) ∈ Icc 0 T ×ˢ K from ⟨⟨hs.1,hs.2.trans ht.2⟩,hx⟩)
  have hsum := hm'.trans (add_le_add (htop t ht' x ((hI.trans hi).trans_lt hbig))
    (mul_le_mul_of_nonneg_left (hlow t ht' x) ha.le))
  exact hbig.not_ge ((absorb_at_maximum (hr x) (div_mul_cancel₀ _ hc.ne')
    (hle t ht' x) hsum).trans hd)

/-- The bracket scale used for the first and second logarithmic derivatives. -/
theorem localized_estimate {Z V W : ℝ → Velocity → ℝ} {T C c D B I : ℝ}
    (σ : ℝ → Velocity → DiffusionFrame) (p : ℝ → Velocity → Velocity)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∃ R, ∀ t ∈ Icc 0 T, ∀ v, R < ‖v‖ → Z t v = 0)
    (hinit : ∀ v, Z 0 v ≤ I)
    (hb : ∀ t ∈ Icc 0 T, ∀ v, V t v ∈ Icc 0 B)
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v, 0 < Z t v →
      scoreOperator (σ t v) (p t v) Z t v ≤ C * (W t v + 1) / bracket v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v,
      scoreOperator (σ t v) (p t v) V t v ≤ (-c * W t v + D) / bracket v)
    (v : Velocity) :
    Z T v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B :=
  localized_estimate_scaled bracket_pos σ p hT hC hc hI hz hv hspace htime hsupp hinit hb hle
    htop hlow v

end FengWangKac.Higher
