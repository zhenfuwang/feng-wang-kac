import FengWangKac.FisherScoreTrace
import FengWangKac.ShortCeiling
import FengWangKac.FisherScoreGradient
import FengWangKac.FisherWeightedBall
import FengWangKac.FisherCeilingLocal

/-!
# Density ceilings from local Landau bounds

The local Hessian estimate gives continuity of the ordinary gradient,
which suffices for the cylinder maximum. Both the weighted and unweighted
ceilings then follow by testing a point at half the supremum on each
finite time interval. No continuity of the Hessian at time zero enters.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {c I M L : ℝ}

/-- The time interval is arbitrary. The local Gaussian upper bound is
used only to ensure that the weighted supremum is finite. -/
private theorem ceiling_of_half (h : LocalLandauInputs a u)
    (W : Velocity → ℝ) (hW : ∀ v, 1 ≤ W v) (A : ℝ)
    (hhalf : ∀ K : ℝ, 1 ≤ K → ∀ T : ℝ,
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ K * W v) →
      ∀ t ∈ Ioc 0 T, ∀ v, K * W v / 2 ≤ u t v → K ≤ A) :
    ∀ t, 0 ≤ t → ∀ v, u t v ≤ max (max 1 a.L₀) A * W v := by
  intro T hT v
  let P := max (max 1 a.L₀) A
  have h₁ : 1 ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : a.L₀ ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have hw₀ (w) : 0 < W w := zero_lt_one.trans_le (hW w)
  obtain ⟨D,hD,α,hα,hupper⟩ := h.local_gaussian_upper T hT
  let S := {x : ℝ | x = P ∨ ∃ t ∈ Ioc 0 T, ∃ w, x = u t w / W w}
  have hmem : P ∈ S := Or.inl rfl
  have hbd : BddAbove S := by
    refine ⟨max P D, ?_⟩
    intro x hx
    rcases hx with rfl | ⟨t,ht,w,rfl⟩
    · exact le_max_left _ _
    have he : exp (-α * ‖w‖ ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    refine (div_le_self (h.pos t ht.1.le w).le (hW w)).trans ?_
    exact (hupper t ⟨ht.1.le,ht.2⟩ w).trans
      ((mul_le_of_le_one_right hD.le he).trans (le_max_right _ _))
  let K := sSup S
  have hPK : P ≤ K := le_csSup hbd hmem
  have hK := h₁.trans hPK
  have hb (t) (ht : 0 ≤ t) (htT : t ≤ T) (w) : u t w ≤ K * W w := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (le_abs_self _).trans ((h.initial.bounded w).trans ((h₀.trans hPK).trans
        (le_mul_of_one_le_right (zero_le_one.trans hK) (hW w))))
    · exact (div_le_iff₀ (hw₀ w)).mp
        (le_csSup hbd (show u t w / W w ∈ S from Or.inr ⟨t,⟨ht,htT⟩,w,rfl⟩))
  refine (hb T hT le_rfl v).trans (mul_le_mul_of_nonneg_right ?_ (hw₀ v).le)
  change K ≤ P
  by_contra! hlt
  have hx : K ≤ max P (K/2) := by
    refine csSup_le ⟨P,hmem⟩ ?_
    intro x hx
    rcases hx with rfl | ⟨t,ht,w,rfl⟩
    · exact le_max_left _ _
    rcases le_total (u t w / W w) (K/2) with hw | hw
    · exact hw.trans (le_max_right _ _)
    have he := hhalf K hK T hb t ht w (by
      rw [show K * W w / 2 = K / 2 * W w by ring]
      exact (le_div_iff₀ (hw₀ w)).mp hw)
    exact (hlt.not_ge (he.trans (le_max_right _ _))).elim
  exact (max_lt hlt (by linarith only [hK])).not_ge hx

/-- A sixth-degree density ceiling using the Fisher bound and ellipticity. -/
theorem fisher_weighted_density_bound_of_local_score_basic (hL : 0 < L) (hc : 0 < c)
    (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6 := by
  let τ := 1 / (64 * π * L)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨G,hG,hgrad⟩ := FisherCeiling.weighted_gradient_from τ 0 hτ.le
    (FisherCoefficient.upper_pos I) hc
  obtain ⟨A,_,ha⟩ := FisherCeiling.weighted_half hG hI
  refine ⟨max (max 1 L) (max (4*L) A), by positivity, ?_⟩
  intro a h₀ u h hl hi
  rw [← h₀]
  refine ceiling_of_half h (fun v => bracket v ^ 6)
    (fun v => one_le_pow₀ (bracket_ge_one v)) (max (4*a.L₀) A) ?_
  intro K hK T hb t ht w hw
  rcases le_total t τ with hs | hs
  · refine le_trans ?_ (le_max_left _ _)
    have hu := h.short_ceiling hL h₀.le t ht.1.le hs w
    linarith only [h₀,hw,hu,le_mul_of_one_le_right (zero_le_one.trans hK)
      (one_le_pow₀ (n := 6) (bracket_ge_one w))]
  refine le_trans ?_ (le_max_right _ _)
  have hg := hgrad K hK T u _ (fun hn => (hτ.not_ge hn).elim) h.classical.choose_spec h.smooth
    h.absolute_gradient_continuous hb (fun s hs => h.fisher_coefficients hs (hi s hs) (hl s hs))
  obtain ⟨hj,hj'⟩ := h.hardy ht.1 (hi t ht.1) w
  exact ha K hK (u t) (fun v => (h.pos t ht.1.le v).le)
    (h.differentiable_nonneg_time t ht.1.le) (hg t hs ht.2) w hw hj hj'

/-- A uniform density ceiling once a moment of order at least thirteen is bounded. -/
theorem fisher_density_bound_of_local_score_basic (hL : 0 < L) (hc : 0 < c)
    (hM : 0 < M) (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ {k : ℕ}, 13 ≤ k → (∀ t, 0 < t → (∫ w, bracket w ^ k * u t w) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P := by
  let τ := 1 / (64 * π * L)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨G,hG,hgrad⟩ := fisher_gradient_estimate_from τ 0 hτ.le (FisherCoefficient.upper_pos I) hc
  obtain ⟨A,_,ha⟩ := FisherCeiling.half_ceiling hG hM hI
  refine ⟨max (max 1 L) (max (4*L) A), by positivity, ?_⟩
  intro a h₀ u h hl hi k hk hm
  rw [← h₀]
  suffices hbound : ∀ t, 0 ≤ t → ∀ v, u t v ≤ max (max 1 a.L₀) (max (4*a.L₀) A) * 1 by
    simpa only [mul_one] using hbound
  refine ceiling_of_half h (fun _ => 1) (fun _ => le_rfl) (max (4*a.L₀) A) ?_
  intro K hK T hb t ht w hw
  simp only [mul_one] at hb hw
  rcases le_total t τ with hs | hs
  · refine le_trans ?_ (le_max_left _ _)
    have hu := h.short_ceiling hL h₀.le t ht.1.le hs w
    linarith only [h₀,hw,hu]
  refine le_trans ?_ (le_max_right _ _)
  have hg := hgrad K hK T u _ (fun hn => (hτ.not_ge hn).elim) h.classical.choose_spec h.smooth
    h.absolute_gradient_continuous hb (fun s hs => h.fisher_coefficients hs (hi s hs) (hl s hs))
  obtain ⟨hj,hj'⟩ := h.hardy ht.1 (hi t ht.1) w
  exact ha K hK (u t) (fun v => (h.pos t ht.1.le v).le)
    (h.differentiable_nonneg_time t ht.1.le) (hg t hs ht.2) hk
    (h.polynomial_integrable ht.1 k) (hm t ht.1) w hw hj hj'

theorem fisher_weighted_density_bound_of_local_score (a : InitialBounds) (hc : 0 < c)
    (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6 := by
  obtain ⟨P,hP,hp⟩ := fisher_weighted_density_bound_of_local_score_basic a.gaussian_pos hc hI
  exact ⟨P,hP,hp rfl⟩

theorem fisher_density_bound_of_local_score (a : InitialBounds) (hc : 0 < c)
    (hM : 0 < M) (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ {k : ℕ}, 13 ≤ k → (∀ t, 0 < t → (∫ w, bracket w ^ k * u t w) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P := by
  obtain ⟨P,hP,hp⟩ := fisher_density_bound_of_local_score_basic a.gaussian_pos hc hM hI
  exact ⟨P,hP,hp rfl⟩

end FengWangKac
