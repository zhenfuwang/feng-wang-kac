import FengWangKac.ShortFisherCoefficients
import FengWangKac.FisherScoreCeiling

/-!
# A positive-time gradient bound with only the upper Gaussian parameter

The inverse-square bound and diffusion estimates hold at all times.
The cylinder estimate can therefore start at any prescribed positive
time. A weighted maximum argument first gives a polynomial density
ceiling, with no appeal to the size of the initial score.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalLandauInputs

variable {L τ : ℝ}

theorem weighted_ceiling_of_initial_upper (hL : 0 < L) :
    ∃ P ≥ (1:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v^6 := by
  let τ := 1/(64*π*L)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨C,hC,c,hc,hcoeff⟩ := coefficients_of_initial_upper hL
  obtain ⟨I,hI,hh⟩ := uniform_hardy_of_initial_upper hL
  obtain ⟨G,hG,hgrad⟩ := FisherCeiling.weighted_gradient_from τ 0 hτ.le hC hc
  obtain ⟨A,_,ha⟩ := FisherCeiling.weighted_half hG hI
  let P := max 1 (max (4*L) A)
  have hP : 1 ≤ P := le_max_left _ _
  refine ⟨P,hP,?_⟩
  intro a h₀ u h T hT v
  obtain ⟨M,hM,α,hα,hu⟩ := h.local_gaussian_upper T hT
  let S := {x : ℝ | ∃ t ∈ Icc 0 T, ∃ w, x = u t w / bracket w^6}
  have hs : S.Nonempty := ⟨_,T,⟨hT,le_rfl⟩,v,rfl⟩
  have hb : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,w,rfl⟩
    refine (div_le_self (h.pos t ht.1 w).le (one_le_pow₀ (bracket_ge_one w))).trans ?_
    exact (hu t ht w).trans (mul_le_of_le_one_right hM.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
        (sq_nonneg _))))
  let K := sSup S
  have hu' (t) (ht : 0 ≤ t) (htT : t ≤ T) (w : Velocity) : u t w ≤ K * bracket w^6 :=
    (div_le_iff₀ (pow_pos (bracket_pos w) _)).mp
      (le_csSup hb (show u t w / bracket w^6 ∈ S from ⟨t,⟨ht,htT⟩,w,rfl⟩))
  refine (hu' T hT le_rfl v).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos (bracket_pos v) _).le)
  by_contra! hgt
  have hK := hP.trans hgt.le
  have hk := zero_lt_one.trans_le hK
  have hg := hgrad K hK T u _ (fun hn => (hτ.not_ge hn).elim)
    h.classical.choose_spec h.smooth h.absolute_gradient_continuous hu'
    (fun s hs => hcoeff h₀ u h s hs.le)
  have hhalf : K ≤ K/2 := by
    refine csSup_le hs ?_
    rintro _ ⟨t,ht,w,rfl⟩
    rw [div_le_iff₀ (pow_pos (bracket_pos _) _),div_mul_eq_mul_div]
    by_contra! hx
    rcases le_total t τ with hsmall|hlarge
    · have h₁ := h.short_ceiling hL h₀.le t ht.1 hsmall w
      have h₂ : 4*L ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hgt.le
      linarith only [hx,h₁,h₂,le_mul_of_one_le_right hk.le
        (one_le_pow₀ (n := 6) (bracket_ge_one w))]
    · obtain ⟨hi,hj⟩ := hh h₀ u h t ht.1 w
      have h₁ := ha K hK (u t) (fun w => (h.pos t ht.1 w).le)
        (h.differentiable_nonneg_time t ht.1) (hg t hlarge ht.2) w hx.le hi hj
      exact hgt.not_ge (h₁.trans ((le_max_right _ _).trans (le_max_right _ _)))
  linarith only [hk,hhalf]

theorem weighted_gradient_of_initial_upper (hL : 0 < L) (hτ : 0 < τ) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t, τ ≤ t → ∀ v, ‖gradient (u t) v‖ ≤ B * bracket v^12 := by
  obtain ⟨C,hC,c,hc,hcoeff⟩ := coefficients_of_initial_upper hL
  obtain ⟨P,hP,hb⟩ := weighted_ceiling_of_initial_upper hL
  obtain ⟨G,hG,hgrad⟩ := FisherCeiling.weighted_gradient_from τ 0 hτ.le hC hc
  have hp := zero_lt_one.trans_le hP
  refine ⟨G*P*√P,by positivity,?_⟩
  intro a h₀ u h t ht
  exact hgrad P hP t u _ (fun hn => (hτ.not_ge hn).elim)
    h.classical.choose_spec h.smooth h.absolute_gradient_continuous
    (fun s hs _ => hb h₀ u h s hs)
    (fun s hs => hcoeff h₀ u h s hs.le) t ht le_rfl

end FengWangKac.LocalLandauInputs
