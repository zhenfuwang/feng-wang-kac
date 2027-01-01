import FengWangKac.BoltzmannDensityGainMorrey

/-! # Strong density gain on all regularizations with a common dissipation coefficient -/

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

theorem scheme (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hp : 0 < κ) (hκ : κ*(1-ν₀) = 1) :
    ∃ F > (0:ℝ), ∀ n t, 0 ≤ t → ∀ Y, 1+PolynomialLimit.dissipation (order j₀+21) S n t ≤ Y →
      Expected volume (fun v => (Relaxation.weight (order j₀) (S.path n t) v)^(2*κ+1))
        (F*Y^(2*κ)) := by
  obtain ⟨R,hR,hr⟩ := UniformScore.global_scheme (order j₀) S hb hu
  obtain ⟨B,hB,hb'⟩ := S.moments (order j₀)
  obtain ⟨I,hI,hi⟩ := UniformScore.uniform (2*j₀+1) S hb
  obtain ⟨K,hK,hk⟩ := slope_bound
  let E := I/2+8*degree j₀^2*B
  have hE : 0 < E := by unfold E; positivity
  refine ⟨(64:ℝ)^(2*κ+1)*(B+2*(2*(4*R)^(2*κ)*(K^2*E))),by positivity,?_⟩
  intro n t ht Y hY
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have h₁ : 1 ≤ Y := le_trans (le_add_of_nonneg_right
    (PolynomialLimit.dissipation_nonneg (order j₀+21) S n ht)) hY
  have h₂ := zero_lt_one.trans_le h₁
  have hm : Expected volume (Relaxation.weight (order j₀) (S.path n t)) B :=
    ⟨Relaxation.weight_int hs (by unfold order; omega),hb' n t ht⟩
  have ha := mass_of_kernel j₀ hs.density hb.exponent.1 hm.integrable
    (fun x => (hr n t ht x).2.trans (mul_le_mul_of_nonneg_left hY hR.le))
  have he : Expected volume (energyDensity (root j₀ (S.path n t))) E :=
    (root_energy j₀ hs).trans (add_le_add (div_le_div_of_nonneg_right (hi n t ht) (by norm_num))
      (mul_le_mul_of_nonneg_left (hb' n t ht) (by positivity)))
  have heq : (fun v => root j₀ (S.path n t) v ^ 2) =
      Relaxation.weight (order j₀) (S.path n t) := funext (square j₀ hs.density)
  rw [← heq] at hm
  have hn (v) : 0 ≤ root j₀ (S.path n t) v :=
    mul_nonneg (Fisher.PowerWeight.weight_pos j₀ v).le (Real.sqrt_nonneg _)
  have hd := power (root_c1 j₀ hs) hn hm he hk hp hκ (by positivity) ha
  simp_rw [square j₀ hs.density] at hd
  refine hd.trans ?_
  rw [← mul_assoc (4:ℝ) R Y,Real.mul_rpow (by positivity : 0 ≤ 4*R) h₂.le]
  have hx : B ≤ B*Y^(2*κ) :=
    le_mul_of_one_le_right hB.le (Real.one_le_rpow h₁ (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (64:ℝ)^(2*κ+1))]

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
