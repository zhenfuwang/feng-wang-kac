import FengWangKac.ParticleFisherDual
import FengWangKac.ParticleFisherSpace

/-!
# Constructing the particle score from finite Fisher information

The distributional bound yields an actual score in L²(F dV) for
each particle. Each component represents the corresponding negative
divergence pairing and obeys the original norm bound. This argument
applies to any nonnegative integrable density, including localized
densities that vanish outside the energy cutoff.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

open ParticleFisher

variable {N : ℕ} {F : Configuration N → ℝ} {I : ℝ}

/-- The distributional inequality produces a weak score, with the
squared L² norm of each particle component bounded by I². -/
theorem ParticleFisherBound.exists_weakScore (h : ParticleFisherBound F I)
    (hI : 0 ≤ I) (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V) :
    ∃ A, HasWeakScore F A ∧ ∀ i, Integrable (fun V => ‖A V i‖ ^ 2 * F V) ∧
      (∫ V, ‖A V i‖ ^ 2 * F V) ≤ I ^ 2 := by
  letI := finite_law hi
  have hb (i : Fin N) (X : testSpace N) :
      ‖functional hi i X‖ ≤ I * ‖toHilbert (law F) X‖ := by
    rw [toHilbert_norm,integral_law hi hn]
    change ‖-(∫ V, particleDivergence X.val i V * F V)‖ ≤ _
    rw [norm_neg,Real.norm_eq_abs]
    exact h i X.val (regular X) (compact X)
  choose y hy hpair using fun i => represent (toHilbert (law F)) (functional hi i) hI (hb i)
  have hrep (i : Fin N) := representative hi hn (y i)
  refine ⟨fun V i => y i V,⟨fun i => (hrep i).1,?_⟩,fun i => ⟨(hrep i).2.1,?_⟩⟩
  · intro i X hx hk
    have he := hpair i ⟨X,hx,hk⟩
    rw [toHilbert_pair,integral_law hi hn] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  · exact (hrep i).2.2.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hy i) 2)

/-- Existence without fixing a numerical Fisher bound. -/
theorem FiniteParticleFisher.exists_weakScore (h : FiniteParticleFisher F)
    (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V) :
    ∃ A, HasWeakScore F A ∧ ∀ i, Integrable (fun V => ‖A V i‖ ^ 2 * F V) := by
  obtain ⟨I,hI,hb⟩ := h
  obtain ⟨A,ha,hs⟩ := hb.exists_weakScore hI hi hn
  exact ⟨A,ha,fun i => (hs i).1⟩

end FengWangKac
