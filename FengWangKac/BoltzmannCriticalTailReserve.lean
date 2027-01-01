import FengWangKac.BoltzmannBalanceTailGlobal

/-! # A lower bound on escape without a full potential estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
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

structure Ready (f : Velocity → ℝ) (γ R : ℝ) : Prop where
  density : Density f
  soft : VerySoft γ
  radius : 0 < R
  moments : ∃ B₂ B₃, Expected volume (Relaxation.weight 2 f) B₂ ∧
    Expected volume (fun w => f w^3) B₃ ∧ 4*(B₂+B₃) ≤ R^2

theorem ready (hl : S.Limit φ u) : ∃ R > (0:ℝ), ∀ t ≥ 0, Ready (u t) γ R := by
  obtain ⟨B₂,_,hh⟩ := hl.moment 2 (by decide)
  let C := 4*(B₂+Fisher.cubicCap f)
  let R := max C 1
  have hu : 1 ≤ R := le_max_right _ _
  have hr : C ≤ R^2 := (le_max_left _ _).trans (le_self_pow₀ hu (by decide))
  exact ⟨R,one_pos.trans_le hu,fun t ht =>
    ⟨hl.density t ht,S.soft,one_pos.trans_le hu,_,_,hh _ ht,hl.cubic ht,hr⟩⟩

theorem Ready.exit (h : Ready f γ R) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (hv : bracket v ≤ U)
    (hj₀ : Integrable (knocked M f v s) (spinLaw γ)) :
    1/2 ≤ retention R U * ∫ x, knocked M f v s x ∂spinLaw γ := by
  have hm := h.density.measurable
  have hf := h.density.nonneg
  have hR := h.radius
  have hc := retention_pos hR hU
  obtain ⟨B₂,B₃,h₂,h₃,h₄⟩ := h.moments
  have hw := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) h₂
  have hb := partner_expected γ v (by fun_prop) h₃
  have hp := ((hw.add hb).scale (by positivity : 0 ≤ (1:ℝ)/R^2)).trans
    (show 1/R^2*(B₂+B₃) ≤ (1:ℝ)/4 by field_simp; linarith only [h₄])
  have hh := small_target h.density hM hs hR hr hu ht γ v
  have hi : Expected (spinLaw γ) (knocked M f v s) (∫ x, knocked M f v s x ∂spinLaw γ) :=
    ⟨hj₀,le_rfl⟩
  obtain ⟨hj,he⟩ := partner_volume γ v hm h.density.integrable
  rw [h.density.mass] at he
  have hy := ((hi.scale hc.le).add hp).add hh
  suffices (1:ℝ) ≤ retention R U * (∫ x, knocked M f v s x ∂spinLaw γ) + 1/4 + 1/4 by linarith
  refine he.symm.trans_le ((integral_mono hj hy.integrable ?_).trans hy.le)
  intro x
  refine clip_scalar (hf (partner v x)) (Spread.weight_nonneg γ x) hR hc.le
    (gate_mem M f (v+kick s x)) ?_
  intro hx
  refine (Damping.clip_weight h.soft hR v x hx).trans ?_
  unfold retention
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v)
    (show -γ ≤ (3:ℝ) by linarith [h.soft.1])
  rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num,Real.rpow_natCast] at ha
  exact ha.trans (pow_le_pow_left₀ (bracket_pos v).le hv 3)

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
