import FengWangKac.KacFisherPropagationSolution
import FengWangKac.ParticleScoreUnique

/-!
# Normalized Fisher information of the weak particle score

The weak divergence bound yields a score with one-particle squared
norm at most I₀. Uniqueness on the support transfers the estimate to
every weak score, including representatives used in the entropy law.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {G : Configuration N → ℝ} {I : ℝ}

/-- The particle Fisher information divided by the particle count. -/
def normalizedParticleFisher (G : Configuration N → ℝ) (A : Configuration N → Configuration N) :=
  (∫ V, ∑ i, ‖A V i‖^2 * G V) / N

theorem ParticleFisherBound.information_le (h : ParticleFisherBound G (√I)) (hI : 0 ≤ I)
    (hi : Integrable G) (hp : ∀ᵐ V ∂volume, 0 ≤ G V) (hn : 0 < N) :
    (∃ A, HasWeakScore G A) ∧
    ∀ A, HasWeakScore G A →
      (∀ i, Integrable (fun V => ‖A V i‖^2 * G V) ∧
        (∫ V, ‖A V i‖^2 * G V) ≤ I) ∧ normalizedParticleFisher G A ≤ I := by
  obtain ⟨B,hb,he⟩ := h.exists_weakScore (sqrt_nonneg _) hi hp
  refine ⟨⟨B,hb⟩,?_⟩
  intro A ha
  have hd (i : Fin N) : Integrable (fun V => ‖A V i‖^2 * G V) ∧
      (∫ V, ‖A V i‖^2 * G V) ≤ I := by
    have ht : (fun V => ‖B V i‖^2 * G V) =ᵐ[volume] (fun V => ‖A V i‖^2 * G V) := by
      filter_upwards [hb.ae_eq_on_support ha] with V hV
      by_cases hz : G V = 0
      · simp [hz]
      rw [hV hz]
    exact ⟨(he i).1.congr ht, (integral_congr_ae ht).symm.trans_le
      ((he i).2.trans_eq (sq_sqrt hI))⟩
  refine ⟨hd,?_⟩
  rw [normalizedParticleFisher,integral_finset_sum _ (fun i _ => (hd i).1),
    div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => (hd i).2)

variable {F : ℝ → Configuration N → ℝ} {a : InitialBounds} {f : Velocity → ℝ}

theorem EnergyLocallyBounded.fisher_information (bF : EnergyLocallyBounded F)
    (hn : 0 < N) (hF : IsWeakKacSolution F) (hf : InitialDensity a f)
    (hi : F 0 =ᵐ[volume] tensorDensity f) (t : ℝ) (ht : 0 ≤ t) :
    (∃ A, HasWeakScore (F t) A) ∧
    ∀ A, HasWeakScore (F t) A →
      (∀ i, Integrable (fun V => ‖A V i‖^2 * F t V) ∧
        (∫ V, ‖A V i‖^2 * F t V) ≤ a.I₀) ∧ normalizedParticleFisher (F t) A ≤ a.I₀ := by
  have hI : 0 ≤ a.I₀ := by
    rw [← hf.fisher]
    exact integral_nonneg fun V => mul_nonneg (sq_nonneg _) (hf.nonneg V)
  exact (bF.particleFisherBound hn hF hf hi t ht).information_le hI
    (hF.integrable ht) (hF.nonneg t ht) hn

end FengWangKac
