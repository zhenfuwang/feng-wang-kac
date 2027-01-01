import FengWangKac.BoltzmannWeakNeighborhoodInterval
import FengWangKac.BoltzmannHSUkDistance

/-! # Controlling the cubic and fourth moments by proximity to a reference orbit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem nearby (hP : 3 < P) (hX : 1 ≤ X) (hf : Density f)
    (_hU : 0 < U) (ha : U^(P-1) ≤ X) (hg : Integrable g) (hr : ∀ v, g v ≤ U)
    (hd : velocityL1 f g ≤ V₀^(1-P))
    (hM : 0 < M) (hm : M ≤ V₀) : tail M f ≤ X*M^(1-P) := by
  have hh : 0 < P-1 := by linarith only [hP]
  rcases le_total U M with hz|hz
  · have he : tail M f ≤ velocityL1 f g := by
      refine integral_mono (excess_int hf hM.le) ((hf.integrable.sub' hg).abs) (fun v => ?_)
      exact max_le ((sub_le_sub_left ((hr v).trans hz) _).trans (le_abs_self _)) (abs_nonneg _)
    exact he.trans (hd.trans ((Real.rpow_le_rpow_of_nonpos hM hm
      (by linarith only [hP] : 1-P ≤ 0)).trans (le_mul_of_one_le_left (by positivity) hX)))
  have he := (Real.rpow_le_rpow hM.le hz hh.le).trans ha
  rw [show 1-P = -(P-1) by ring,Real.rpow_neg hM.le,← div_eq_mul_inv]
  exact (tail_le_one hf hM).trans ((one_le_div (by positivity)).mpr he)

theorem medium (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hq : Regular b γ₁ q₀) (hU : 0 < U)
    (hr : ∀ t ≥ 0, ∀ v, q₀ t v ≤ U) (ha : U^(P-1) ≤ X)
    (hw : ∀ t ∈ Icc 0 T, velocityL1 (u₀ t) (q₀ t) ≤ V₀^(1-P)) : Low u b γ T K P X V₀ := by
  refine Or.inr (fun t ht M hM hm => ?_)
  rw [tail_eq (hl.agreement hu he ht)]
  exact nearby h.power h.level (Cooling.density (hu.slice _ ht))
    hU ha (hq.density ht.1).integrable (hr _ ht.1) (hw t ht) hM hm

theorem entry (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hq : Regular b γ₁ q₀) (hU : 0 < U)
    (hr : ∀ t ≥ 0, ∀ v, q₀ t v ≤ U) (ha : U^(P-1) ≤ X)
    (hw : ∀ t ∈ Icc 0 T, velocityL1 (u₀ t) (q₀ t) ≤ V₀^(1-P)) :
    Expected volume (fun v => u₀ T v^3) (cube P X) ∧
    Expected volume (Relaxation.weight 4 (u₀ T)) B := by
  have ht := right_mem_Icc.mpr hu.time
  have hz := medium h hl hu he hq hU hr ha hw
  have h₁ := h.interval hl hb hu he hi hN hz
  have hx := zero_lt_one.trans_le h.level
  have hh (t) (ht : t ∈ Icc 0 T) := cubic (Cooling.density (hu.slice _ ht))
    h.power (decay_eq (hl.agreement hu he ht) (h₁ t ht)) hx
  have h₂ := h.bounds hu (by rwa [he]) (fun t ht => (hh t ht).trans (le_add_of_nonneg_right
    zero_le_one)) _ ht
  exact ⟨hh _ ht, Cooling.lower_moment (hu.slice _ ht) (by omega) h₂ (by omega)⟩

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
