import FengWangKac.BoltzmannCriticalWindowMean

/-! # Excluding high velocities using global weighted cubic bounds -/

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

theorem automatic (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hε : 0 < ε) (hA : 0 < A) (hc : 0 < c) (P W₀ e : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ U ≥ M^ε, ∀ T, test u (T-c/M^e) T P e W₀ A M U := by
  obtain ⟨R,hr,hR⟩ := exists_gt (max 0 ((P-3)/ε)) |>.imp fun R h => max_lt_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (3*W₀+R)
  obtain ⟨B,hB,hb'⟩ := UniformScore.cubic n hl hb
  have hh := (div_lt_iff₀ hε).mp hR
  have he := BalanceTail.powers (show ε*(-R)+(-2) < 1-P by linarith) hA (c*B)
  filter_upwards [he,eventually_ge_atTop 1] with M hm hM
  have h₀ := one_pos.trans_le hM
  intro U hu T
  have hU := (Real.one_le_rpow hM hε.le).trans hu
  have h₁ := one_pos.trans_le hU
  have h₂ (t) : exterior u M U t ≤ B*U^(-(3*W₀+R))*M^(-2:ℝ) := by
    have ht := le_max_left (0:ℝ) t
    have hs := remote (P := (3*W₀+R)/3) (hl.density _ ht) h₀ hU
      (by linarith only [hn]) (hb' _ ht)
    rwa [show 3*((3*W₀+R)/3) = 3*W₀+R by ring] at hs
  have hz : T-c/M^e ≤ T := sub_le_self _ (by positivity)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hz
    ((continuous hl h₀ U).intervalIntegrable _ _) intervalIntegrable_const (fun t _ => h₂ t)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,
    neg_add,Real.rpow_add h₁] at hi
  rw [Real.rpow_add h₀,Real.rpow_mul h₀.le] at hm
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < M^ε) hu (neg_nonpos.mpr hr.le)
  unfold test
  apply hi.trans
  calc
    _ = U^(-(3*W₀))*(c*B*(U^(-R)*M^(-2:ℝ)))/M^e := by ring
    _ ≤ U^(-(3*W₀))*(c*B*((M^ε)^(-R)*M^(-2:ℝ)))/M^e := by gcongr
    _ ≤ U^(-(3*W₀))*(A*M^(1-P))/M^e := by gcongr
    _ = _ := by rw [Real.rpow_sub h₀ (1-P) e]; ring

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
