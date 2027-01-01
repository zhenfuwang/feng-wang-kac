import FengWangKac.BoltzmannLossWindowAverage

/-! # Backward smallness of the rescaled cubic excess at every time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
open HighTail (Weak)

theorem radius_choice (hε : 0 < ε) (I : ℝ) :
    ∃ L > (0:ℝ), 2*(L^2*(I/4)) ≤ ε := by
  have ht : Tendsto (fun L : ℝ => 2*(L^2*(I/4))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun L : ℝ => 2*(L^2*(I/4))) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  exact (eventually_mem_nhdsWithin.and (ht.eventually (ge_mem_nhds hε))).exists

/-- This holds for each terminal time, even when its height is not known to be finite. -/
theorem backward (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (ht : 0 ≤ T) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) T, T-t ≤ H/M^A →
      tail M (u t) ≤ ε/M^2 := by
  obtain ⟨L,hL,he⟩ := radius_choice hε (Fisher.information f)
  obtain ⟨r,hr,hh⟩ := LeftPeak.backward_mass hl hb P₂ ht
    (by positivity : 0 < H/L^A) (by positivity : 0 < π*4/3*(L/2))
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (L/r)] with M hM hm
  intro t ht' hτ
  have h₀ := div_pos hL hM
  have h₁ : L/M < r := (div_lt_iff₀ hM).mpr
    (((div_lt_iff₀ hr).mp hm).trans_eq (mul_comm _ _))
  have h₂ : T-t ≤ H/L^A*(L/M)^A := by
    rw [Real.div_rpow hL.le hM.le]
    exact hτ.trans_eq (by field_simp)
  have h₃ (v) := (hh (L/M) ⟨h₀,h₁⟩ t ht' h₂ v).trans_eq
    (show π*4/3*(L/2)*(L/M)^2 = π*4/3*(L/M)^3*(M/2) by field_simp)
  exact (estimate hl ht'.1 h₀ h₃).trans (le_trans
    (le_of_eq (by rw [div_pow]; ring))
    (div_le_div_of_nonneg_right he (sq_nonneg M)))

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
