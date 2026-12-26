import FengWangKac.FisherGradient
import FengWangKac.FisherCeilingBall
import FengWangKac.MomentGrowth

/-!
# A time-uniform density bound from the inverse-square estimate

On each finite interval choose the least upper bound of the density,
enlarged to contain one and the initial bound. The local upper envelope
makes this number finite. If it exceeds the claimed global constant,
some positive-time point has at least half the height of the supremum.
No spatial maximum or time of first contact is required.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
open Moment

variable {C c I M : ℝ}

/-- The moment and inverse-square bounds are only used at positive
times. Their constants and the coefficient estimates are independent
of the observation horizon and of the local Gaussian profile. -/
theorem fisher_density_bound (a : InitialBounds) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      LocalGaussianUpper u → (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ {k : ℕ}, 13 ≤ k →
      (∀ t, 0 < t → Integrable (fun w => bracket w ^ k * u t w) ∧
        (∫ w, bracket w ^ k * u t w) ≤ M) →
      (∀ t, 0 < t → ∀ y, Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * u t w) ∧
        (∫ w, (‖w-y‖ ^ 2)⁻¹ * u t w) ≤ I) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P := by
  obtain ⟨G,hG,hgrad⟩ := fisher_gradient_estimate a hC hc
  obtain ⟨A,hA,ha⟩ := FisherCeiling.half_ceiling hG hM hI
  let P := max (max 1 a.L₀) A
  have h₁ : 1 ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : a.L₀ ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have hP : 0 < P := zero_lt_one.trans_le h₁
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hh hu hcoeff k hk hm hhardy T hT v
  obtain ⟨D,_,α,hα,hupper⟩ := hu T hT
  let S := {x : ℝ | x = P ∨ ∃ t ∈ Ioc 0 T, ∃ w, x = u t w}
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
    exact (hupper t ⟨ht.1.le,ht.2⟩ w).trans
      ((mul_le_of_le_one_right hD' he).trans (le_max_right _ _))
  let K := sSup S
  have hPK : P ≤ K := le_csSup hbd hmem
  have hK := h₁.trans hPK
  have hb (t) (ht : 0 ≤ t) (htT : t ≤ T) (w) : u t w ≤ K := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (le_abs_self _).trans ((hi.bounded w).trans (h₀.trans hPK))
    · exact le_csSup hbd (show u t w ∈ S from Or.inr ⟨t,⟨ht,htT⟩,w,rfl⟩)
  have hg := hgrad K hK T u σ hi h hs hh hb hcoeff
  refine (hb T hT le_rfl v).trans ?_
  by_contra! hlt
  have hx : K ≤ max P (K/2) := by
    refine csSup_le ⟨P,hmem⟩ ?_
    intro x hx
    rcases hx with rfl | ⟨t,ht,w,rfl⟩
    · exact le_max_left _ _
    rcases le_total (u t w) (K/2) with hw | hw
    · exact hw.trans (le_max_right _ _)
    obtain ⟨hm₁,hm₂⟩ := hm t ht.1
    obtain ⟨hi₁,hi₂⟩ := hhardy t ht.1 w
    have he := ha K hK (u t) (h.nonneg t ht.1.le) ((h.space t ht.1).differentiable (by simp))
      (hg t ht.1.le ht.2) hk hm₁ hm₂ w hw hi₁ hi₂
    exact (hlt.not_ge (he.trans (le_max_right _ _))).elim
  exact (max_lt hlt (by linarith only [hK])).not_ge hx

end FengWangKac
