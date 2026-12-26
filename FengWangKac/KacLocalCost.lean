import FengWangKac.MollifiedScore
import FengWangKac.Dissipation
import FengWangKac.KacTestRegularity

/-!
# Local entropy and production for the particle equation

Local entropy is unnormalized. Its production contains a flux term
from the spatial test. For an energy multiplier the flux term vanishes
by radial degeneracy of the Coulomb kernel.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

def localEntropy (χ F : Configuration N → ℝ) : ℝ :=
  ∫ V, χ V * (F V * log (F V))

def localEntropyTest (χ : Configuration N → ℝ) (n : ℕ) (F : Configuration N → ℝ)
    (V : Configuration N) : ℝ :=
  χ V * (log (particleMollify n F V) + 1)

def localEntropyPair (χ F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (i j : Fin N) (V : Configuration N) : ℝ :=
  χ V * pairCost V (A V) i j * F V + (log (F V) + 1) *
    ⟪particleGradient χ i V - particleGradient χ j V,
      F V • coulomb (V i - V j) (A V i - A V j)⟫_ℝ

def localEntropyCost (χ F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (V : Configuration N) : ℝ :=
  χ V * collisionForm V (A V) * F V + (log (F V) + 1) *
    ((∑ i, ∑ j ∈ Finset.Ioi i, ⟪particleGradient χ i V - particleGradient χ j V,
      F V • coulomb (V i - V j) (A V i - A V j)⟫_ℝ) / N)

/-- The spatial and temporal integrability assertions are separate,
since a real-valued Bochner integral is zero on nonintegrable functions. -/
def LocalKacEntropyLaw (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop :=
  ∀ χ : Configuration N → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ V ∈ tsupport χ, Function.Injective V) →
    (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (localEntropyCost χ (F s) (A s))) ∧
    ∀ r t, 0 ≤ r → r ≤ t →
      IntervalIntegrable (fun s => ∫ V, localEntropyCost χ (F s) (A s) V) volume r t ∧
      (∫ s in r..t, ∫ V, localEntropyCost χ (F s) (A s) V) =
        localEntropy χ (F r) - localEntropy χ (F t)

theorem localEntropyCost_eq_sum (χ F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (V : Configuration N) :
    localEntropyCost χ F A V = (∑ i, ∑ j ∈ Finset.Ioi i, localEntropyPair χ F A i j V) / N := by
  have he (i : Fin N) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  simp only [localEntropyCost,localEntropyPair,collisionForm,he,Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end FengWangKac
