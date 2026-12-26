import FengWangKac.FisherLocalGradient
import FengWangKac.FisherWeightedBall
import FengWangKac.FisherCeilingLocal

/-!
# Polynomial density growth from Fisher information

Take the supremum of the density divided by the sixth power of the
Japanese bracket on each finite interval. At half of this supremum,
the local gradient estimate and the inverse-square integral force a
bound uniform in the length of the interval and in the local Gaussian
parameters. No uniform moment bound enters the argument.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
open Moment

variable {C c I : ℝ}

theorem fisher_weighted_density_bound (a : InitialBounds) (hC : 0 < C) (hc : 0 < c)
    (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      LocalGaussianUpper u → (∀ t, 0 < t → Coefficients (u t) C c) →
      (∀ t, 0 < t → ∀ y, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * u t w) ∧
        (∫ w, (‖w-y‖ ^ 2)⁻¹ * u t w) ≤ I) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6 := by
  obtain ⟨G,hG,hgrad⟩ := FisherCeiling.weighted_gradient a hC hc
  obtain ⟨A,hA,ha⟩ := FisherCeiling.weighted_half hG hI
  let P := max (max 1 a.L₀) A
  have h₁ : 1 ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : a.L₀ ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have hP : 0 < P := zero_lt_one.trans_le h₁
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hu hcoeff hhardy T hT v
  obtain ⟨D,_,α,hα,hupper⟩ := hu T hT
  let S := {x : ℝ | x = P ∨ ∃ t ∈ Ioc 0 T, ∃ w, x = u t w / bracket w ^ 6}
  have hmem : P ∈ S := Or.inl rfl
  have hbd : BddAbove S := by
    refine ⟨max P D, ?_⟩
    intro x hx
    rcases hx with rfl | ⟨t,ht,w,rfl⟩
    · exact le_max_left _ _
    have hD := (h.nonneg _ ht.1.le w).trans (hupper t ⟨ht.1.le,ht.2⟩ w)
    have hD' : 0 ≤ D := nonneg_of_mul_nonneg_left hD (exp_pos _)
    have he : exp (-α * ‖w‖ ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    refine (div_le_self (h.nonneg _ ht.1.le w) (one_le_pow₀ (bracket_ge_one w))).trans ?_
    exact (hupper t ⟨ht.1.le,ht.2⟩ w).trans
      ((mul_le_of_le_one_right hD' he).trans (le_max_right _ _))
  let K := sSup S
  have hPK : P ≤ K := le_csSup hbd hmem
  have hK := h₁.trans hPK
  have hb (t) (ht : 0 ≤ t) (htT : t ≤ T) (w) : u t w ≤ K * bracket w ^ 6 := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (le_abs_self _).trans ((hi.bounded w).trans ((h₀.trans hPK).trans
        (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ (bracket_ge_one w)))))
    · exact (div_le_iff₀ (pow_pos (bracket_pos _) 6)).mp
        (le_csSup hbd (show u t w / bracket w ^ 6 ∈ S from Or.inr ⟨t,⟨ht,htT⟩,w,rfl⟩))
  have hg := hgrad K hK T u σ hi h hs hh hb hcoeff
  refine (hb T hT le_rfl v).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (bracket_pos _).le _))
  by_contra! hlt
  have hx : K ≤ max P (K/2) := by
    refine csSup_le ⟨P,hmem⟩ ?_
    intro x hx
    rcases hx with rfl | ⟨t,ht,w,rfl⟩
    · exact le_max_left _ _
    rcases le_total (u t w / bracket w ^ 6) (K/2) with hw | hw
    · exact hw.trans (le_max_right _ _)
    obtain ⟨hi₁,hi₂⟩ := hhardy t ht.1 w
    have he := ha K hK (u t) (h.nonneg t ht.1.le) ((h.space t ht.1).differentiable (by simp))
      (hg t ht.1.le ht.2) w (by
        rw [show K * bracket w ^ 6 / 2 = K / 2 * bracket w ^ 6 by ring]
        exact (le_div_iff₀ (pow_pos (bracket_pos _) 6)).mp hw) hi₁ hi₂
    exact (hlt.not_ge (he.trans (le_max_right _ _))).elim
  exact (max_lt hlt (by linarith only [hK])).not_ge hx

theorem fisher_weighted_density_bound_of_local (a : InitialBounds) (hc : 0 < c)
    (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6 := by
  obtain ⟨P,hP,hb⟩ := fisher_weighted_density_bound a (FisherCoefficient.upper_pos I) hc hI
  refine ⟨P,hP,?_⟩
  intro u h hh hl hi
  exact hb u _ h.initial h.classical.choose_spec h.smooth hh h.local_gaussian_upper
    (fun t ht => h.fisher_coefficients ht (hi t ht) (hl t ht))
    (fun t ht => h.hardy ht (hi t ht))

end FengWangKac
