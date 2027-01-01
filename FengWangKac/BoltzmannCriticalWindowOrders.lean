import FengWangKac.BoltzmannCriticalWindowRemote

/-! # Cubic initialization and the ratio of the two density scales -/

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

theorem order (hγ : VerySoft γ) (hc : γ+ν₀ < -2) (hν : 0 < ν₀)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hd : -2-γ < d*(P*ν₀/3)) :
    ∃ Q > P, 0 < BalanceTail.exponent γ Q ∧ Q-3 < d*(Q-P) := by
  have ht := (index_mem hγ).1
  have hp : 3 < P := by linarith only [he,mul_lt_mul_of_pos_left hc hP]
  have hi : 1-3*index γ = -2-γ := by unfold index; ring
  have hx : 1-P*index γ = P*ν₀/3 := exponent_eq he
  have hs : 1 < d := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ P*ν₀/3)
    linarith only [hd,hx,hi,mul_lt_mul_of_pos_right hp ht]
  have h₁ := sub_pos.mpr hs
  have h₂ : (d*P-3)/(d-1) < 1/index γ := by
    rw [div_lt_div_iff₀ h₁ ht]
    linarith only [hd,hi,congrArg (d*·) hx]
  obtain ⟨Q,hq,hq'⟩ := exists_between h₂
  have hh := (div_lt_iff₀ h₁).mp hq
  have h₃ := (lt_div_iff₀ ht).mp hq'
  refine ⟨Q,?_,sub_pos.mpr h₃,by linarith only [hh]⟩
  apply lt_of_mul_lt_mul_right _ h₁.le
  linarith only [hh,hp]

theorem cubic_start (hl : S.Limit φ u) (hQ : 3 ≤ Q) :
    ∃ B ≥ (1:ℝ), ∀ U ≥ (1:ℝ), 1 ≤ B*U^(Q-3) ∧
      ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ B*U^(Q-3)*M^(1-Q) := by
  let B := max 1 (Fisher.cubicCap f)
  have hb : 1 ≤ B := le_max_left _ _
  have hn := sub_nonneg.mpr hQ
  refine ⟨B,hb,fun U hu => ⟨one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hu hn),?_⟩⟩
  intro t ht M hm
  have hM := hm.1
  have hx : Expected volume (fun v => bracket v^(0:ℕ) * u t v^3) B := by
    simpa using (hl.cubic ht).trans (show Fisher.cubicCap f ≤ B from le_max_right _ _)
  have he := remote (P := 0) (hl.density _ ht) hM le_rfl (by norm_num) hx
  rw [Real.one_rpow,mul_one] at he
  have h₁ : outer M (u t) 1 = Superlevel.excess M (u t) := by
    ext v
    exact indicator_of_mem (show v ∈ {v | 1 ≤ bracket v} from bracket_ge_one v) _
  rw [CriticalTail.remainder,h₁] at he
  refine he.trans ?_
  rw [show (-2:ℝ) = (Q-3)+(1-Q) by ring,Real.rpow_add hM,← mul_assoc]
  have := one_pos.trans_le hb
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hM.le hm.2 hn) this.le) (by positivity)

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
