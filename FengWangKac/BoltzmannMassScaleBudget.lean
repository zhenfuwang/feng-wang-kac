import FengWangKac.BoltzmannMassScaleProfile

/-! # Controlling sustained mass over a time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem budget (hl : S.Limit φ u) (hs : 0 ≤ s)
    (ha : 0 < A) (hα : 0 < a) (hb : A < a*b₁) (hC : LogPeak.size f ≤ C)
    (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (hu : ∀ᵐ t ∂volume.restrict (Ioc s T), Concentration (u t) a C (Z₁ t))
    (n : ℕ) :
    Budget u A b₁ s T (MassTime.radius (n+1)) (C^b₁ * increasing A * ∫ t in Ioc s T, term A (a*b₁) Z₁ n t) := by
  intro R hR τ d X hτ hd ht hx hh
  rw [twice] at hR
  have hp := (radius_pos _).trans_le hR.1
  have hi := term_int hm hz A (a*b₁) s T n
  have hi' : Ioc τ (τ+d) ⊆ Ioc s T := Ioc_subset_Ioc hτ ht
  have hC' := (size_pos f).trans_le hC
  have hc : 0 < C^b₁ * increasing A := by unfold increasing; positivity
  have h₁ : (∫ _ in Ioc τ (τ+d), X^b₁/R^A) ≤
      ∫ t in Ioc τ (τ+d), (C^b₁ * increasing A) * term A (a*b₁) Z₁ n t := by
    refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
      ((hi.mono_set hi').const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hi' hu] with t ht' hu'
    have ht₀ := (hs.trans hτ).trans ht'.1.le
    obtain ⟨w,hw⟩ := hh t ⟨ht'.1.le,ht'.2⟩
    exact MorreyTest.scale hC' ha hα hb (hz t) hx hR ((LogPeak.ceiling hl ht₀ hp hw).trans hC)
      (le_of_mul_le_mul_right (hw.trans (hu' R ⟨hp,hR.2.trans (radius_one _)⟩ w)) (sq_pos_of_pos hp))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
      (le_add_of_nonneg_right hd.le),add_sub_cancel_left,← mul_div_assoc,integral_const_mul] at h₁
  exact (div_le_iff₀ (by positivity : 0 < R^A)).mp (h₁.trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
      (ae_of_all _ (term_nn hz A (a*b₁) n)) (Eventually.of_forall fun _ ht' => hi' ht')) hc.le))

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
