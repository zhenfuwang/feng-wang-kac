import FengWangKac.GeneratorIntegral
import FengWangKac.Dissipation

/-!
# Chain rule for the particle generator

A scalar composition multiplies each pair flux by the first derivative.
Taking the difference of the two particle divergences produces a second
derivative term with exactly the normalization of the collision form.
The identities for divergences hold away from pair collisions.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {φ : Configuration N → ℝ} {β : ℝ → ℝ}

/-- The one-variable chain rule along a particle coordinate. -/
theorem particleGradient_comp_scalar (hβ : Differentiable ℝ β) (hφ : Differentiable ℝ φ)
    (i : Fin N) (V : Configuration N) :
    particleGradient (β ∘ φ) i V = deriv β (φ V) • particleGradient φ i V := by
  have h := (hβ (φ V)).hasDerivAt.comp_hasFDerivAt V (hφ V).hasFDerivAt
  rw [particleGradient_eq h.differentiableAt,particleGradient_eq (hφ V),h.fderiv,
    ContinuousLinearMap.smul_comp,map_smulₛₗ]
  rfl

theorem kacPairFlux_comp_scalar (hβ : Differentiable ℝ β) (hφ : Differentiable ℝ φ)
    (i j : Fin N) : kacPairFlux (β ∘ φ) i j =
      fun V => deriv β (φ V) • kacPairFlux φ i j V := by
  funext V
  rw [kacPairFlux,particleGradient_comp_scalar hβ hφ,particleGradient_comp_scalar hβ hφ,
    ← smul_sub,kacPairFlux,coulomb,coulomb,real_inner_smul_right,mul_div_assoc,mul_smul,
    ← smul_sub,smul_comm]

private theorem pair_chain (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ)
    {i j : Fin N} {V : Configuration N} (hne : V i ≠ V j) :
    particleDivergence (kacPairFlux (β ∘ φ) i j) i V -
      particleDivergence (kacPairFlux (β ∘ φ) i j) j V =
    deriv β (φ V) * (particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V) +
    deriv (deriv β) (φ V) * pairCost V (fun a => particleGradient φ a V) i j := by
  have hd := hφ.differentiable (by simp)
  obtain ⟨hb,hb'⟩ := contDiff_infty_iff_deriv.mp hβ
  have hdb := hb'.differentiable (by simp)
  have hx := differentiableAt_kacPairFlux hφ hne
  rw [kacPairFlux_comp_scalar hb hd]
  change particleDivergence (fun W => (deriv β ∘ φ) W • kacPairFlux φ i j W) i V -
      particleDivergence (fun W => (deriv β ∘ φ) W • kacPairFlux φ i j W) j V = _
  rw [particleDivergence_smul (hdb.comp hd V) hx,particleDivergence_smul (hdb.comp hd V) hx,
    add_sub_add_comm,← mul_sub,← inner_sub_left,particleGradient_comp_scalar hdb hd,
    particleGradient_comp_scalar hdb hd,← smul_sub,real_inner_smul_left]
  rfl

/-- Chain rule for the full normalized Kac generator, with the collision
form as the quadratic term. -/
theorem kacGenerator_comp_scalar_ae (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ) :
    ∀ᵐ V ∂volume, kacGenerator (β ∘ φ) V =
      deriv β (φ V) * kacGenerator φ V +
      deriv (deriv β) (φ V) * collisionForm V (fun i => particleGradient φ i V) := by
  have hfree : ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i < j → V i ≠ V j := by
    simp only [ae_all_iff]
    exact fun _ _ h => ae_velocities_ne h.ne
  filter_upwards [hfree] with V hv
  simp only [kacGenerator,collisionForm,filter_lt_eq_Ioi,← mul_div_assoc,← add_div,
    mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
    pair_chain hβ hφ (hv i j (mem_Ioi.mp hj))

end FengWangKac
