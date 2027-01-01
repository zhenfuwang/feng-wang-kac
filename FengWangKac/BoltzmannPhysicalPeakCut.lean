import FengWangKac.BoltzmannPhysicalPeakPassage
import FengWangKac.BoltzmannPhysicalPeakCover

/-! # Retaining the damping on a closed subset of the regular set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}

theorem cut_int (hc : ContinuousOn Z₀ E₀) (hw : IsClosed E₁) (he : E₁ ⊆ E₀)
    (hs : s ≤ t) : IntervalIntegrable (E₁.indicator Z₀) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs,IntegrableOn,
    integrable_indicator_iff hw.measurableSet,IntegrableOn,Measure.restrict_restrict hw.measurableSet]
  have hi := (hc.mono (inter_subset_left.trans he : E₁ ∩ Icc s t ⊆ E₀)).integrableOn_compact (μ := volume)
    (isCompact_Icc.inter_left hw)
  exact hi.mono_set (inter_subset_inter_right _ Ioc_subset_Icc_self)

theorem cut (ho : IsOpen E₀) (hs : s ≤ t) (hf : ContinuousOn F (Icc s t))
    (hn : ∀ r ∈ Icc s t, 0 ≤ F r) (hz : ∀ r ∈ Icc s t, r ∉ E₀ → F r = 0)
    (hG : 0 < G) (hi : IntervalIntegrable B₀ volume s t) (hb : ∀ r, 0 ≤ B₀ r)
    (hp : 0 < p) (hc : ContinuousOn Z₀ E₀) (hZ : ∀ r, 0 ≤ Z₀ r)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → Icc a b ⊆ E₀ → Estimate F B₀ Z₀ p G a b)
    (hw : IsClosed E₁) (he : E₁ ⊆ E₀) :
    Estimate F B₀ (E₁.indicator Z₀) p G s t := by
  have hB (a b) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable B₀ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hi).mono_set (Ioc_subset_Ioc ha hb)
  have hu : Icc s t ⊆ E₀ ∪ E₁ᶜ := fun r _ => or_iff_not_imp_right.mpr
    (fun hh => he (not_not.mp hh))
  refine glue hs ho hw.isOpen_compl hu hB (fun _ _ _ hab _ => cut_int hc hw he hab) ?_
  intro a b ha hab hb' hv
  rcases hv with hr|hr
  · have hd := intervalIntegral.integral_mono_on (μ := volume) hab (cut_int hc hw he hab)
      ((hc.mono hr).intervalIntegrable_of_Icc hab)
      (fun r _ => indicator_le_self' (fun _ _ => hZ _) r)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hp.le)).trans (h a b ha hab hb' hr)
  have hz' : (∫ r in a..b, E₁.indicator Z₀ r) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun _ h => indicator_of_notMem (hr h) _
  unfold Estimate
  rw [hz',mul_zero,add_zero]
  have hv := Icc_subset_Icc ha hb'
  refine passage ho hab (hf.mono hv) (fun r hh => hn r (hv hh))
    (fun r hh => hz r (hv hh)) hG (hB _ _ ha hab hb') hb ?_
  intro r hy he'
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hp.le
    (intervalIntegral.integral_nonneg hy.1 (fun _ _ => hZ _))))
    (h _ _ ha hy.1 (hy.2.trans hb') he')

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
