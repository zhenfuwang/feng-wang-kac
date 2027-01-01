import FengWangKac.BoltzmannMixedWindowMean

/-! # An integral lower bound forces a positive fraction of the time window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def activeTimes (F₁ : ℝ → ℝ) (s T A : ℝ) := Ioc s T ∩ {t | A < F₁ t}

theorem duration (hh : Continuous F₁) (hs : s ≤ T) (hA : 0 < A) (hB : 0 < B)
    (hY : 0 < Y) (hC : 0 < C) (hD : 0 < D) (ht : T-s = D/B)
    (hh' : ∀ t ∈ Ioo s T, F₁ t ≤ A*Y)
    (he : Y/2 < C*B*(∫ t in s..T, F₁ t)) :
    (4*C*A)⁻¹ < B*volume.real (activeTimes F₁ s T ((4*C*D)⁻¹*Y)) := by
  let δ := (4*C*D)⁻¹*Y
  let E := {t | δ < F₁ t}
  have hd : 0 < δ := by unfold δ; positivity
  have hm : MeasurableSet E := measurableSet_lt measurable_const hh.measurable
  have hi : IntegrableOn (fun _ => A*Y) (Ioc s T) := integrable_const _
  have hj : IntegrableOn (E.indicator fun _ => A*Y) (Ioc s T) := hi.indicator hm
  have hk : IntegrableOn (fun _ => δ) (Ioc s T) := integrable_const _
  have hf : IntegrableOn F₁ (Ioc s T) :=
    hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle : (∫ t in Ioc s T, F₁ t) ≤
      ∫ t in Ioc s T, δ+E.indicator (fun _ => A*Y) t := by
    refine integral_mono_ae hf (hk.add hj) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
    by_cases ht' : δ < F₁ t
    · simp only [indicator_of_mem (show t ∈ E from ht')]
      exact (hh' t h).trans (le_add_of_nonneg_left hd.le)
    simp only [indicator_of_notMem (show t ∉ E from ht'),add_zero]
    exact le_of_not_gt ht'
  rw [integral_add hk hj,integral_indicator hm,Measure.restrict_restrict hm,
    inter_comm E,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    Real.volume_real_Ioc_of_le hs,ht] at hle
  rw [intervalIntegral.integral_of_le hs] at he
  have ha := he.trans_le (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C*B))
  have hz : C*B*(D/B*δ) = Y/4 := by unfold δ; field_simp
  rw [mul_add,hz] at ha
  rw [inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 4*C*A)]
  apply lt_of_mul_lt_mul_right _ hY.le
  change 1*Y < B*volume.real (Ioc s T ∩ E)*(4*C*A)*Y
  linarith only [ha]

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
