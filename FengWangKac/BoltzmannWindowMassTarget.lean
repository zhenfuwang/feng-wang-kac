import FengWangKac.BoltzmannCriticalTailGlobal

/-! # Only the local mass controls returns from bounded collision partners -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

def target (M d : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  (closedBall v d).indicator (gate M f)

theorem localized (hf : Density f) (hM : 0 < M) (v : Velocity) (d : ℝ) :
    Expected volume (target M d f v) ((∫ y in closedBall v d, f y)/M) := by
  refine ⟨(gate_int hf hM).indicator measurableSet_closedBall,?_⟩
  rw [target,integral_indicator measurableSet_closedBall,le_div_iff₀' hM,← integral_const_mul]
  exact integral_mono ((gate_int hf hM).integrableOn.const_mul _) hf.integrable.integrableOn
    (gate_low hf M)

theorem local_target (hf : Density f) (hM : 0 < M) (hs : FoldAngle s)
    (hR : 0 < R) (hr : 0 < r) (hu : r ≤ s)
    (ht : 256*R*((∫ y in closedBall v d, f y)/M) ≤ r^3) (γ : ℝ) :
    Expected (spinLaw γ) (fun x => R * (Spread.weight γ x * target M d f v (v + kick s x)))
      (1/4) := by
  have hm : Measurable (target M d f v) :=
    (gate_meas hf.measurable M).indicator measurableSet_closedBall
  refine ((kick_volume γ v hs hm (localized hf hM v d)).scale hR.le).trans ?_
  have hx : r/4 ≤ sin (s/2) := by linarith only [hu,sine_quarter hs]
  have ht' := pow_le_pow_left₀ (by positivity) hx 3
  have hp : 0 < sin (s/2) := by linarith
  rw [← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [ht,ht']

theorem kick_local (hs : FoldAngle s) (hR : 0 < R)
    (hc : s * ((1+R)*bracket v) ≤ d) (h : bracket (partner v J₁) ≤ R) :
    v + kick s J₁ ∈ closedBall v d := by
  have hx := norm_sub_le v (partner v J₁)
  have hj : |J₁.1| ≤ (1+R)*bracket v := by
    rw [partner,sub_sub_cancel,spoke_norm] at hx
    have hm := (norm_le_bracket _).trans h
    unfold partner at hm
    linarith only [hx,hm,norm_le_bracket v,mul_le_mul_of_nonneg_left (bracket_ge_one v) hR.le]
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,kick_norm]
  have hl : |sin (s/2)| ≤ s := abs_sin_le_abs.trans (by
    rw [abs_of_nonneg (half_pos hs.1).le]
    linarith only [hs.1])
  exact (mul_le_mul hl hj (abs_nonneg _) hs.1.le).trans hc

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
