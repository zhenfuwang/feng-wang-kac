import FengWangKac.BoltzmannDensityGainScheme

/-! # Pass the strong density estimate to every slice of finite cost -/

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

theorem limit (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hp : 0 < κ) (hκ : κ*(1-ν₀) = 1) :
    ∃ F > (0:ℝ), ∀ t > 0, limitCost (order j₀+21) S φ t ≠ ⊤ →
      Expected volume (fun v => (Relaxation.weight j₀ (u t) v)^(2*κ+1))
        (F*(WeightedEndpoint.major (order j₀) S φ t)^(2*κ)) := by
  obtain ⟨F,hF,h⟩ := scheme j₀ S hb hu hp hκ
  refine ⟨F,hF,?_⟩
  intro t ht hc
  have hd := hl.density t ht.le
  have hr (i : ℕ) (v : Velocity) : 0 ≤ Relaxation.weight i (u t) v :=
    mul_nonneg (pow_nonneg (bracket_pos v).le i) (hd.nonneg v)
  have hh : Expected volume (fun v => (Relaxation.weight (order j₀) (u t) v)^(2*κ+1))
      (F*(WeightedEndpoint.major (order j₀) S φ t)^(2*κ)) := by
    refine expected_frequently
      (fun n => (h (φ n) t ht.le _ le_rfl).integrable)
      (fun n => ae_of_all _ fun v => Real.rpow_nonneg
        (mul_nonneg (pow_nonneg (bracket_pos v).le _) ((S.positive _ ht.le).pos v).le) _)
      ?_ ((cost_frequently _ S ht hc).mono fun n hn => (h (φ n) t ht.le _ ?_).le)
    · filter_upwards [hl.pointwise t ht.le] with v hv
      exact (hv.const_mul (bracket v^order j₀)).rpow_const (Or.inr (by positivity))
    · unfold WeightedEndpoint.major
      linarith only [hn]
  have hm : Measurable bracket := by unfold bracket; fun_prop
  apply hh.mono (((hm.pow_const j₀).mul hd.measurable).pow_const (2*κ+1))
    (fun v => Real.rpow_nonneg (hr _ v) _)
  intro v
  exact Real.rpow_le_rpow (hr _ v) (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by unfold order; omega)) (hd.nonneg v))
    (by positivity)

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
