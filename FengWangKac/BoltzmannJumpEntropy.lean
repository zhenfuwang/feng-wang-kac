import FengWangKac.BoltzmannEntropyCost
import FengWangKac.BoltzmannCancellation

/-! # Entropy production for a reversible jump and a positive reference law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G : α → ℝ} {J : Jump μ}

def likelihood (F G : α → ℝ) (a : α) := F a / G a

namespace Jump

def logFlux (J : Jump μ) (F G : α → ℝ) (z : α × Direction) :=
  F z.1 * log (likelihood F G (J.target z) / likelihood F G z.1)

def costFlux (J : Jump μ) (F G : α → ℝ) (z : α × Direction) :=
  G z.1 * ell (likelihood F G z.1) (likelihood F G (J.target z))

def excessFlux (J : Jump μ) (F G : α → ℝ) (z : α × Direction) :=
  F z.1 * (G (J.target z) / G z.1 - 1)

/-- Finite real-valued terms require the jump to preserve the positive support
almost everywhere. The extended cost detects failure of this requirement. -/
structure FiniteTerms (J : Jump μ) (F G : α → ℝ) : Prop where
  support : ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z)
  logarithm : Integrable (J.logFlux F G) J.law
  cost : Integrable (J.costFlux F G) J.law
  excess : Integrable (J.excessFlux F G) J.law

theorem entropy_algebra (J : Jump μ) (F : α → ℝ) (hg : ∀ a, 0 < G a)
    (z : α × Direction) :
    J.logFlux F G z + J.costFlux F G z - J.excessFlux F G z =
      G z.1 * likelihood F G (J.target z) - G (J.target z) * likelihood F G z.1 := by
  have he := congrArg (G z.1 * ·)
    (ell_identity (likelihood F G z.1) (likelihood F G (J.target z)))
  have hh : G z.1 * likelihood F G z.1 = F z.1 := mul_div_cancel₀ _ (hg _).ne'
  dsimp only at he
  rw [mul_add,← mul_assoc,hh,mul_sub,hh] at he
  unfold logFlux costFlux excessFlux
  rw [he]
  unfold likelihood
  field_simp [(hg z.1).ne',(hg (J.target z)).ne']
  ring

theorem FiniteTerms.balance (h : J.FiniteTerms F G) (hg : ∀ a, 0 < G a) :
    (∫ z, J.logFlux F G z ∂J.law) + (∫ z, J.costFlux F G z ∂J.law) =
      ∫ z, J.excessFlux F G z ∂J.law := by
  rw [← integral_add h.logarithm h.cost,← sub_eq_zero,
    ← integral_sub (h.logarithm.add'' h.cost) h.excess]
  apply J.antisymmetric
  intro z
  simp only [J.entropy_algebra F hg,target_flip,neg_sub]
  rfl

theorem FiniteTerms.pointwise (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) :
    ∀ᵐ z ∂J.law, 0 ≤ J.costFlux F G z ∧
      ENNReal.ofReal (J.costFlux F G z) = ENNReal.ofReal (G z.1) *
        extendedEll (likelihood F G z.1) (likelihood F G (J.target z)) := by
  filter_upwards [h.support,J.ae_first hf,J.ae_target hf] with z hs hx hy
  have ht : 0 < likelihood F G z.1 → 0 < likelihood F G (J.target z) := by
    intro hp
    exact div_pos (hs ((div_pos_iff_of_pos_right (hg z.1)).mp hp)) (hg _)
  obtain ⟨hn,he⟩ := ell_finite (div_nonneg hx (hg z.1).le)
    (div_nonneg hy (hg (J.target z)).le) ht
  refine ⟨mul_nonneg (hg _).le hn,?_⟩
  simp only [costFlux,likelihood,ENNReal.ofReal_mul (hg _).le,he]

end Jump
end FengWangKac.Boltzmann
