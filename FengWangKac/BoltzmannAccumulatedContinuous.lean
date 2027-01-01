import FengWangKac.BoltzmannAccumulatedMass

/-! # Continuity of spatial suprema with an unbounded velocity weight -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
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
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}
open MassTime (radius_pos radius_one twice)

theorem mass_diff (hf : Density f) (hg : Density g) (r : ℝ) (x : Velocity) :
    mass f r x - mass g r x ≤ velocityL1 f g := by
  rw [mass,mass,← integral_sub hf.integrable.integrableOn hg.integrable.integrableOn]
  have hi := hf.integrable.sub hg.integrable
  exact (integral_mono hi.integrableOn hi.abs.integrableOn (fun _ => le_abs_self _)).trans
    (setIntegral_le_integral hi.abs (ae_of_all _ fun _ => abs_nonneg _))

theorem weighted_diff (ha : 0 ≤ a) (hb : 0 ≤ B) (hw : 0 ≤ W₀)
    (hh : W₀ * (W₀ * c) ≤ B) (hd : c-a ≤ K) :
    W₀*c ≤ √(B*K) + W₀*a := by
  rw [← sub_le_iff_le_add,← mul_sub]
  by_cases hp : 0 ≤ c-a
  · apply Real.le_sqrt_of_sq_le
    rw [show (W₀*(c-a))^2 = W₀*(W₀*(c-a))*(c-a) by ring]
    exact mul_le_mul (le_trans (by gcongr; linarith) hh) hd hp hb
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos hw (not_le.mp hp).le) (Real.sqrt_nonneg _)

theorem peak_change (hl : S.Limit φ u) (hj : 0 < j) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : r ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ B)
    (hh : ∀ x, (bracket x ^ j)^3 * ((bracket x ^ j)^3 * mass (u s) r x) ≤ B) :
    peak (u s) j r ≤ √(B*velocityL1 (u s) (u t)) + peak (u t) j r := by
  apply peak_le
  intro x
  have hx := bracket_pos x
  have hf := hl.density _ hs
  have hg := hl.density _ ht
  refine le_trans ?_ (add_le_add le_rfl (le_peak hj hl ht hr x))
  exact weighted_diff (mass_nn hg _ _) hb (by positivity)
    (hh x) (mass_diff hf hg _ _)

theorem continuous_peak (hl : S.Limit φ u) (hj : 0 < j) (hr : r ∈ Ioc (0:ℝ) 1) :
    Continuous (fun t : ℝ => peak (u (max 0 t)) j r) := by
  obtain ⟨B,hB,hh⟩ := bounded hj hl
  rw [continuous_iff_continuousAt]
  intro t
  have he : Tendsto (fun y => √(B*(S.modulus*|max 0 y-max 0 t|))) (𝓝 t) (𝓝 0) := by
    have hh' : Continuous (fun y : ℝ => √(B*(S.modulus*|max 0 y-max 0 t|))) := by fun_prop
    simpa using hh'.tendsto t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) ?_
  intro y
  dsimp only
  rw [Real.dist_eq,abs_le]
  have hy := le_max_left (0:ℝ) y
  have ht := le_max_left (0:ℝ) t
  have h₁ := peak_change hl hj hy ht hr hB.le (hh _ hy r hr)
  have h₂ := peak_change hl hj ht hy hr hB.le (hh _ ht r hr)
  rw [velocityL1_comm] at h₂
  have h₃ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hl.lipschitz hy ht) hB.le)
  constructor <;> linarith only [h₁,h₂,h₃]

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
