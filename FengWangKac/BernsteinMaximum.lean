import FengWangKac.BernsteinAbsorption

/-!
# The localized maximum principle of Proposition 2.5

We bound the value at an arbitrary space-time point. The cutoff can
depend on time. Uniform spatial support is only needed up to the
observation time, and the proof covers a maximum at the final time.
-/

noncomputable section

open Set Real Filter
open scoped ContDiff InnerProductSpace

namespace FengWangKac

private theorem positive_maximum {T M : ℝ} {v : Velocity} {u : ℝ → Velocity → ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M) (hv : M < u T v)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ∃ R, ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → u t x = 0)
    (hi : ∀ x, u 0 x ≤ M) :
    ∃ t ∈ Ioc 0 T, ∃ x, M < u t x ∧ (∀ y, u t y ≤ u t x) ∧
      (∀ s ∈ Icc 0 t, u s x ≤ u t x) := by
  obtain ⟨R, hR⟩ := hs
  let B := Metric.closedBall (0 : Velocity) (max R ‖v‖)
  have hvB : v ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Velocity) (max R ‖v‖))
  have hTv : (T,v) ∈ Icc 0 T ×ˢ B := ⟨⟨ht, le_rfl⟩, hvB⟩
  obtain ⟨⟨t,x⟩, ⟨ht', hx⟩, hmax⟩ := hcompact.exists_isMaxOn ⟨_, hTv⟩
    (hc.mono fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have hp : M < u t x := hv.trans_le (hmax hTv)
  refine ⟨t, ⟨?_, ht'.2⟩, x, hp, ?_, ?_⟩
  · exact lt_of_le_of_ne ht'.1 (fun he => by
      change 0 = t at he
      subst t
      exact hp.not_ge (hi x))
  · intro y
    by_cases hy : y ∈ B
    · exact hmax (show (t,y) ∈ Icc 0 T ×ˢ B from ⟨ht',hy⟩)
    · unfold B at hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [hR t ht' y ((le_max_left _ _).trans_lt hy)]
      exact hm.trans hp.le
  · intro s hs'
    exact hmax (show (s,x) ∈ Icc 0 T ×ˢ B from ⟨⟨hs'.1, hs'.2.trans ht'.2⟩,hx⟩)

private theorem bernstein_at_max {u : ℝ → Velocity → ℝ} {t : ℝ} {v : Velocity}
    (ht : 0 < t) (hc : ContDiff ℝ (1+1) (u t))
    (hd : DifferentiableAt ℝ (fun s => u s v) t)
    (hx : ∀ x, u t x ≤ u t v) (hs : ∀ s ∈ Icc 0 t, u s v ≤ u t v)
    (σ : DiffusionFrame) (p : Velocity) (Y : ℝ) :
    gradient (u t) v = 0 ∧ 0 ≤ bernsteinOperator σ p Y u t v := by
  have hm : IsLocalMax (u t) v := Eventually.of_forall hx
  have hg : gradient (u t) v = 0 := by rw [gradient, hm.fderiv_eq_zero, map_zero]
  refine ⟨hg, ?_⟩
  have hn := frameLaplacian_le_at_max hc (f := fun _ => 0) contDiff_const
    (v := v) (fun x => by simpa using hx x) σ
  have h0 : frameLaplacian σ (fun _ => 0) v = 0 := by
    simp [frameLaplacian, directionalSecond]
  rw [h0] at hn
  have hb : frameBilinear σ p 0 = 0 := by simp [frameBilinear]
  rw [bernsteinOperator, hg, hb, mul_zero, sub_zero]
  exact sub_nonneg.mpr (hn.trans (time_nonneg_at_max ht hd hs))

/-- The error functional for a time-dependent cutoff. -/
def bernsteinError (σ : DiffusionFrame) (Y : ℝ) (χ : ℝ → Velocity → ℝ)
    (t : ℝ) (v : Velocity) : ℝ :=
  max (deriv (fun s => χ s v) t) 0 + |frameLaplacian σ (χ t) v| +
    (2 + 4*Y) * frameQuadratic σ (gradient (χ t) v) / χ t v

/-- A second scale B can compensate for growth in the cutoff error.
The drift W and the denominator Y can differ. -/
theorem bernstein_scaled_maximum {T I M D C c : ℝ}
    {Ψ χ Y W B : ℝ → Velocity → ℝ} {p : ℝ → Velocity → Velocity}
    {σ : ℝ → Velocity → DiffusionFrame}
    (hc : 0 < c) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry (fun t v => χ t v * Ψ t v)) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (χ t) ∧ ContDiff ℝ (1+1) (Ψ t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => χ s v) t ∧
      DifferentiableAt ℝ (fun s => Ψ s v) t)
    (hsupp : ∃ R, ∀ t ∈ Icc 0 T, ∀ v, R < ‖v‖ → χ t v = 0)
    (hinit : ∀ v, χ 0 v * Ψ 0 v ≤ I)
    (hχ : ∀ t ∈ Ioc 0 T, ∀ v, χ t v ∈ Icc 0 M)
    (hY : ∀ t ∈ Ioc 0 T, ∀ v, 1 ≤ Y t v)
    (hW : ∀ t ∈ Ioc 0 T, ∀ v, 1 ≤ W t v)
    (hB : ∀ t ∈ Ioc 0 T, ∀ v, 0 < B t v)
    (hell : ∀ t ∈ Ioc 0 T, ∀ v, c / bracket v ^ 3 * (Y t v * B t v * Ψ t v) ≤
      frameQuadratic (σ t v) (p t v))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ v, bernsteinOperator (σ t v) (p t v) (W t v) Ψ t v ≤
      frameQuadratic (σ t v) (p t v) / Y t v * (C + C * √(Ψ t v) - Ψ t v))
    (herr : ∀ t ∈ Ioc 0 T, ∀ v, 0 < χ t v →
      bracket v ^ 3 * bernsteinError (σ t v) (Y t v) χ t v ≤ D * B t v)
    (v : Velocity) :
    χ T v * Ψ T v ≤ max I (max (M * (4*C^2 + 4*C)) (4*D/c)) := by
  let K := max I (max (M * (4*C^2 + 4*C)) (4*D/c))
  have hK : 0 ≤ K := hI.trans (le_max_left _ _)
  by_contra! hv
  obtain ⟨R, hR⟩ := hsupp
  obtain ⟨t, ht, x, hx, hxm, htm⟩ :=
    positive_maximum (u := fun t v => χ t v * Ψ t v) hT hK hv hcont
      ⟨R, fun t ht x h => by simp only [hR t ht x h, zero_mul]⟩
      (fun x => (hinit x).trans (le_max_left _ _))
  have hpos : 0 < χ t x * Ψ t x := hK.trans_lt hx
  have ha := hχ t ht x
  have ha' : 0 < χ t x := lt_of_le_of_ne ha.1 fun he => by
    rw [← he, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hz := pos_of_mul_pos_right hpos ha.1
  have hlarge : 4*C^2 + 4*C ≤ Ψ t x := by
    by_contra! h
    exact hx.not_ge ((mul_le_mul ha.2 h.le hz.le (ha.1.trans ha.2)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨hχs, hΨs⟩ := hspace t ht.1
  obtain ⟨hχt, hΨt⟩ := htime t ht.1 x
  obtain ⟨hg, hm⟩ := bernstein_at_max (u := fun t x => χ t x * Ψ t x) ht.1
    (hχs.mul hΨs) (hχt.mul hΨt) hxm htm (σ t x) (p t x) (W t x)
  rw [bernsteinOperator_mul hχs hΨs hχt hΨt,
    bernstein_mixed _ (hχs.differentiable (by simp) x) (hΨs.differentiable (by simp) x) ha' hg] at hm
  have hQ := bernstein_absorption_scaled (dt := deriv (fun s => χ s x) t)
    (lap := frameLaplacian (σ t x) (χ t) x) (σ t x) (p t x) (gradient (χ t) x)
    ha' (hY t ht x) (hW t ht x) hz hlarge (hpde t ht x) hm
  have hb := hB t ht x
  have he := herr t ht x ha'
  have hy := zero_lt_one.trans_le (hY t ht x)
  have hQ' : χ t x * frameQuadratic (σ t x) (p t x) / (4 * (Y t x * B t x)) ≤
      bernsteinError (σ t x) (Y t x) χ t x / B t x := by
    rw [← mul_assoc (4 : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right hQ hb.le
  have hD := bernstein_elliptic_bound ha' hc (mul_pos hy hb)
    (pow_pos (bracket_pos x) 3) (hell t ht x) hQ' (by
      rw [← mul_div_assoc, div_le_iff₀ hb]
      exact he)
  exact hx.not_ge (hD.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Proposition 2.5. The constants I, M and D bound the initial product,
the cutoff itself and the weighted error on its positivity set. -/
theorem bernstein_localized_maximum {T I M D C c : ℝ}
    {Ψ χ Y : ℝ → Velocity → ℝ} {p : ℝ → Velocity → Velocity}
    {σ : ℝ → Velocity → DiffusionFrame}
    (hc : 0 < c) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry (fun t v => χ t v * Ψ t v)) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (χ t) ∧ ContDiff ℝ (1+1) (Ψ t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => χ s v) t ∧
      DifferentiableAt ℝ (fun s => Ψ s v) t)
    (hsupp : ∃ R, ∀ t ∈ Icc 0 T, ∀ v, R < ‖v‖ → χ t v = 0)
    (hinit : ∀ v, χ 0 v * Ψ 0 v ≤ I)
    (hχ : ∀ t ∈ Ioc 0 T, ∀ v, χ t v ∈ Icc 0 M)
    (hY : ∀ t ∈ Ioc 0 T, ∀ v, 1 ≤ Y t v)
    (hell : ∀ t ∈ Ioc 0 T, ∀ v, c / bracket v ^ 3 * (Y t v * Ψ t v) ≤
      frameQuadratic (σ t v) (p t v))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ v, bernsteinOperator (σ t v) (p t v) (Y t v) Ψ t v ≤
      frameQuadratic (σ t v) (p t v) / Y t v * (C + C * √(Ψ t v) - Ψ t v))
    (herr : ∀ t ∈ Ioc 0 T, ∀ v, 0 < χ t v →
      bracket v ^ 3 * bernsteinError (σ t v) (Y t v) χ t v ≤ D)
    (v : Velocity) :
    χ T v * Ψ T v ≤ max I (max (M * (4*C^2 + 4*C)) (4*D/c)) := by
  refine bernstein_scaled_maximum (B := fun _ _ => 1) (Y := Y) (W := Y)
    (p := p) (σ := σ) hc hI hT hcont hspace htime hsupp hinit hχ hY hY
    (fun _ _ _ => zero_lt_one) ?_ hpde ?_ v
  · simpa only [mul_one] using hell
  · simpa only [mul_one] using herr

end FengWangKac
