import FengWangKac.BoltzmannPeakSeriesAnnuli

/-! # Summation on overlapping backward time intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

theorem countable {F : ℝ → ℝ} {E : ℕ → Set ℝ} {U : Set ℝ}
    (hf : Measurable F) (hn : ∀ y, 0 ≤ F y) (hv : ∀ i, 0 ≤ V₀ i)
    (hs : Summable V₀) (hu : U ⊆ ⋃ i, E i)
    (h : ∀ i, Expected (volume.restrict (E i)) F (V₀ i)) :
    Expected (volume.restrict U) F (∑' i, V₀ i) := by
  have hh : (∫⁻ y in U, ENNReal.ofReal (F y)) ≤ ENNReal.ofReal (∑' i, V₀ i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hv hs]
    refine (lintegral_mono_set hu).trans ((lintegral_iUnion_le E _).trans ?_)
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (h i).integrable (ae_of_all _ hn)]
    exact ENNReal.ofReal_le_ofReal (h i).le
  have hi : IntegrableOn F U := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hv)).mp hh

def test (A T : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  if t < T then inverseGrowth A (T-t) (reciprocal (u t))/(T-t) else 0

theorem test_nn (A T : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :
    0 ≤ test A T u t := by
  unfold test
  split_ifs with h
  · exact div_nonneg (inverseGrowth_nn (sub_pos.mpr h) (reciprocal_nn _) A) (sub_nonneg.mpr h.le)
  exact le_rfl

theorem test_meas (hl : S.Limit φ u) (A T : ℝ) : Measurable (test A T u) := by
  have hh := reciprocal_meas hl.joint
  unfold test inverseGrowth
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
    measurable_const

theorem on_band (hl : S.Limit φ u) (A : ℝ) (hD : 0 < D) (hK : 0 ≤ K)
    (h : ∀ t ∈ band T D, inverseGrowth A (T-t) (reciprocal (u t)) ≤ K) :
    Expected (volume.restrict (band T D)) (test A T u) (8*K) := by
  have hh : Expected (volume.restrict (band T D)) (fun _ => 8*K/D) (8*K) := by
    refine ⟨by unfold band; exact integrable_const _,?_⟩
    rw [setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (band_measure hD T)
      (by positivity : 0 ≤ 8*K/D)).trans_eq (mul_div_cancel₀ _ hD.ne')
  refine hh.mono_ae (test_meas hl _ _) (ae_of_all _ (test_nn A T u)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := max 0 (T-D)) (b := T-D/8))] with t ht
  have hx := (locations ht).2.2
  have he : t < T := by linarith only [hD,hx]
  rw [test,if_pos he,div_le_div_iff₀ (sub_pos.mpr he) hD]
  exact (mul_le_mul (h t ht) hx hD.le hK).trans_eq (by ring)

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
