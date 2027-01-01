import FengWangKac.BoltzmannPeakAbsoluteSum

/-! # Controlling the negative variation near zero by the physical expenditure there -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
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
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

def low (F B₀ : ℝ → ℝ) (δ : ℝ) := (Ioi 0 ∩ F ⁻¹' Iio (2*δ)).indicator B₀

theorem low_nn (hb : ∀ r, 0 ≤ B₀ r) (F : ℝ → ℝ) (δ r : ℝ) :
    0 ≤ low F B₀ δ r := by
  exact indicator_nonneg (fun _ _ => hb _) _

theorem low_int (hc : ContinuousOn F (Ioi 0)) (hi : IntegrableOn B₀ (Ioc s t)) (δ : ℝ) :
    IntegrableOn (low F B₀ δ) (Ioc s t) :=
  hi.integrable.indicator (hc.isOpen_inter_preimage isOpen_Ioi isOpen_Iio).measurableSet

theorem low_drop (hc : ContinuousOn F (Ioi 0)) (hs : 0 < s) (hst : s ≤ t)
    (hg : 0 < G) (hb : ∀ r, 0 ≤ B₀ r) (hi : IntegrableOn B₀ (Ioc s t))
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → F a ≤ F b + G*(∫ r in a..b, B₀ r))
    (hδ : 0 < δ) :
    min (F s) δ ≤ min (F t) δ + G*(∫ r in s..t, low F B₀ δ r) := by
  let L := Ioi 0 ∩ F ⁻¹' Iio (2*δ)
  let U := Ioi 0 ∩ F ⁻¹' Ioi δ
  have hu : Icc s t ⊆ L ∪ U := by
    intro r hr
    have h₁ := hs.trans_le hr.1
    by_cases h₂ : F r < 2*δ
    · exact Or.inl ⟨h₁,h₂⟩
    exact Or.inr ⟨h₁,show δ < F r by linarith only [h₂,hδ]⟩
  have hB (a b) (ha : s ≤ a) (hab : a ≤ b) (hb' : b ≤ t) :
      IntervalIntegrable (low F B₀ δ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((low_int hc hi δ).mono_set (Ioc_subset_Ioc ha hb'))
  suffices Estimate (fun t => min (F t) δ) (low F B₀ δ) (fun _ => 0) 0 G s t by
    simpa only [Estimate,zero_mul,add_zero] using this
  refine glue hst (hc.isOpen_inter_preimage isOpen_Ioi isOpen_Iio)
    (hc.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi) hu hB
    (fun _ _ _ _ _ => intervalIntegrable_const) ?_
  intro a b ha hab hb' he
  simp only [Estimate,zero_mul,add_zero]
  have hn := mul_nonneg hg.le (intervalIntegral.integral_nonneg (μ := volume)
    hab (fun r _ => low_nn hb F δ r))
  rcases he with he|he
  · have hx : (∫ r in a..b, low F B₀ δ r) = ∫ r in a..b, B₀ r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact fun _ h => indicator_of_mem (he h) _
    rw [hx] at hn ⊢
    rcases le_total (F b) δ with h₁|h₁
    · rw [min_eq_left h₁]
      exact (min_le_left _ _).trans (h a b ha hab hb')
    rw [min_eq_right h₁]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hn)
  rw [min_eq_right (le_of_lt (show δ < F b from (he (right_mem_Icc.mpr hab)).2))]
  exact (min_le_right _ _).trans (le_add_of_nonneg_right hn)

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
