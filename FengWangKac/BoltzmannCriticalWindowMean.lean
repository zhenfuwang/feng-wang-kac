import FengWangKac.BoltzmannCriticalWindowSelection

/-! # An averaged critical regularity criterion on every left neighborhood -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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

/-- The time integral is normalized by the critical window length and the critical excess.
The threshold absorbs the fixed multiplier of the length. -/
def Mean (u : ℝ → Velocity → ℝ) (T P e c W₀ A : ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∀ U ≥ (1:ℝ), test u (T-c/M^e) T P e W₀ A M U

theorem Mean.along (h : Mean u T P e c W₀ A)
    (hW : 0 < W₀) (hδ : 0 < δ) (Q : ℝ) : Along u T P e c W₀ Q δ A := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m] with U hU hm'
  intro M hM
  have hp := hU.trans_le hM
  exact hm M (hm'.trans hM) _ (speed_one hδ (by positivity) hW)

theorem regular_mean (h : LocallyBounded u T) (ht : 0 < T) (he : 0 < e)
    (hc : 0 < c) (hA : 0 < A) (P W₀ : ℝ) : Mean u T P e c W₀ A := by
  obtain ⟨d,hd,m,_,hm⟩ := h
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m,
    shrinking ht he c,shrinking hd he c] with M hM hp h₁ h₂
  intro U hU
  have hu := one_pos.trans_le hU
  have hz : T-c/M^e ≤ T := sub_le_self _ (by positivity)
  have h₀ : (∫ t in (T-c/M^e)..T, exterior u M U t) = 0 := by
    refine (intervalIntegral.integral_congr
      (g := fun _ : ℝ => (0:ℝ)) ?_).trans (by simp)
    intro t ht'
    rw [uIcc_of_le hz] at ht'
    have hn := (sub_nonneg.mpr h₁.le).trans ht'.1
    have hv := hm t (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [ht'.1,ht'.2,h₂,hd])
    rw [exterior,max_eq_right hn,CriticalTail.remainder]
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with v hv'
    have hx : Superlevel.excess M (u t) v = 0 := max_eq_right (sub_nonpos.mpr (hv'.trans hp))
    simp [outer,Set.indicator,hx]
  unfold test
  rw [h₀]
  positivity

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c) :
    ∃ A > (0:ℝ), ∀ T > (0:ℝ), Mean u T P (P*ν₀/3) c (3/ν₀) A ↔ LocallyBounded u T := by
  have hν := hb.exponent.1
  have hp : 0 < P*ν₀/3 := by positivity
  obtain ⟨Q,hq,_,hq'⟩ := CriticalTail.order S.soft hc hP he hp
  obtain ⟨δ,hδ,A,hA,h⟩ := selection hl hb hc hP he hc' hq hq'
  exact ⟨A,hA,fun T ht => ⟨fun h' => h T ht (h'.along (by positivity) hδ Q),
    fun hh => regular_mean hh ht hp hc' hA _ _⟩⟩

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
