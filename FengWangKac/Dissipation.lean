import FengWangKac.Coercivity
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# From the finite collision form to relative entropy dissipation

The integrated estimate uses an arbitrary field of scores. This allows the
classical gradient or a separately constructed weak logarithmic gradient.
Integrability is explicit whenever two integrals are compared.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ}

/-- Particlewise gradients of the logarithmic likelihood ratio for classical
densities. Applications to weak solutions require a separate identification. -/
def relativeScore (F G : Configuration N → ℝ) (V : Configuration N) (i : Fin N) :
    Velocity :=
  gradient (fun v => Real.log (F (Function.update V i v) / G (Function.update V i v))) (V i)

/-- The extra division by N converts Γ to the integrand of the normalized
dissipation of Lemma 3.4, including its density factor. -/
def dissipationDensity (F : Configuration N → ℝ)
    (P : Configuration N → Configuration N) (V : Configuration N) : ℝ :=
  collisionForm V (P V) * F V / N

def dissipation (F : Configuration N → ℝ) (P : Configuration N → Configuration N) : ℝ :=
  ∫ V, dissipationDensity F P V

/-- The weighted projected Fisher information integrand, including its normalization. -/
def projectedFisherDensity (F : Configuration N → ℝ)
    (P : Configuration N → Configuration N) (V : Configuration N) : ℝ :=
  (∑ i, particleWeights V i * ‖projected (particleWeights V) V (P V) i‖ ^ 2) * F V / N

theorem collisionForm_nonneg (V p : Configuration N) : 0 ≤ collisionForm V p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    coulomb_nonneg _ _) (Nat.cast_nonneg _)

theorem dissipation_nonneg {F : Configuration N → ℝ} (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (P : Configuration N → Configuration N) : 0 ≤ dissipation F P := by
  apply integral_nonneg_of_ae
  filter_upwards [hF] with V h
  exact div_nonneg (mul_nonneg (collisionForm_nonneg V (P V)) h) (Nat.cast_nonneg _)

/-- The integrated inequality in Lemma 5.10. The lower bound on κ is only
needed where the density is positive. This covers any law supported on the
good configurations once Lemma 5.2 supplies the uniform spectral bound. -/
theorem projected_fisher_le_dissipation (hN : 0 < N)
    {F : Configuration N → ℝ} {P : Configuration N → Configuration N} {c : ℝ}
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hk : ∀ᵐ V ∂volume, 0 < F V →
      c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V))
    (hi : Integrable (projectedFisherDensity F P)) (hd : Integrable (dissipationDensity F P)) :
    c * (∫ V, projectedFisherDensity F P V) ≤ dissipation F P := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul c) hd
  filter_upwards [hF, hk] with V hf hc
  rcases hf.eq_or_lt with h | h
  · simp [projectedFisherDensity, dissipationDensity, ← h]
  unfold projectedFisherDensity dissipationDensity
  rw [← mul_div_assoc, ← mul_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ h.le
  apply le_trans _ (anisotropic_coercivity V (P V) hN)
  exact mul_le_mul_of_nonneg_right (hc h) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (particleWeights_pos V i).le (sq_nonneg _))

end FengWangKac
