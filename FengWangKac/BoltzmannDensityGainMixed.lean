import FengWangKac.BoltzmannDensityGainLimit

/-! # A strong mixed norm beyond the Fisher cubic on every translated time interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace DensityGain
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
open Fisher.LocalCap.Nested.Endpoint.Polynomial
variable {ξ : Velocity} {j₀ : ℕ} {g₀ : ℝ → ℝ} {g₁ : ℕ → Velocity → ℝ}
variable {p₁ p₂ Z₁ W₃ : ℝ}
open Fisher.PowerWeight PolynomialLimit WeightedEndpoint
variable (j₀ : ℕ)

/-- The spatial L^p norm to the time exponent p/(p-1). -/
def timePower (u : ℝ → Velocity → ℝ) (P t : ℝ) :=
  (∫ v, (Relaxation.weight j₀ (u t) v)^P)^((P-1)⁻¹)

theorem time_measurable (hl : S.Limit φ u) (P : ℝ) :
    Measurable (timePower j₀ u P) := by
  have hm : Measurable bracket := by unfold bracket; fun_prop
  have hd := ((((hm.comp measurable_snd).pow_const j₀).mul hl.joint).pow_const P)
  exact (hd.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.pow_const _

theorem mixed (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hp : 0 < κ) (hκ : κ*(1-ν₀) = 1) :
    (∀ᵐ t ∂volume.restrict (Ioi 0), Integrable
      (fun v => (Relaxation.weight j₀ (u t) v)^(2*κ+1))) ∧
    ∃ B > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (timePower j₀ u (2*κ+1)) (B*(1+(t-s))) := by
  obtain ⟨F,hF,h⟩ := limit j₀ hl hb hu hp hκ
  obtain ⟨K,hK,hk⟩ := UniformScore.major_intervals (order j₀) S hb
  have hx : ∀ᵐ t ∂volume.restrict (Ioi 0), Expected volume
      (fun v => (Relaxation.weight j₀ (u t) v)^(2*κ+1))
      (F*(WeightedEndpoint.major (order j₀) S φ t)^(2*κ)) := by
    have hh (m : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) m → limitCost (order j₀+21) S φ t ≠ ⊤ :=
      (ae_restrict_iff' measurableSet_Ioc).mp (finite_cost _ S φ (Nat.cast_nonneg m))
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_all_iff.mpr hh)]
      with t ht hh'
    obtain ⟨m,hm⟩ := exists_nat_ge t
    exact h t ht (hh' m ⟨ht,hm⟩)
  refine ⟨hx.mono (fun _ e => e.integrable),F^((2*κ)⁻¹)*K,by positivity,?_⟩
  intro s t hs hst
  rw [mul_assoc]
  refine ((hk φ s t hs hst).scale (by positivity : 0 ≤ F^((2*κ)⁻¹))).mono_ae
    (time_measurable j₀ hl _) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (integral_nonneg fun v => Real.rpow_nonneg
      (mul_nonneg (pow_nonneg (bracket_pos _).le _) ((hl.density r (hs.trans hr.1.le)).nonneg v)) _) _
  have hi : Ioc s t ⊆ Ioi 0 := fun _ e => hs.trans_lt e.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono hi le_rfl) hx]
    with r hr he
  have hn (v) : 0 ≤ Relaxation.weight j₀ (u r) v :=
    mul_nonneg (pow_nonneg (bracket_pos v).le _) ((hl.density r (hs.trans hr.1.le)).nonneg v)
  unfold timePower
  rw [add_sub_cancel_right]
  refine (Real.rpow_le_rpow (integral_nonneg fun v => Real.rpow_nonneg (hn v) _)
    he.le (by positivity : 0 ≤ (2*κ)⁻¹)).trans_eq ?_
  have hm := (major_pos (order j₀) S φ r).le
  rw [Real.mul_rpow hF.le (by positivity),Real.rpow_rpow_inv hm (by positivity)]

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
