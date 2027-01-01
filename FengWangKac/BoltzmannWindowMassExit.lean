import FengWangKac.BoltzmannWindowMassTarget

/-! # Escape from a large superlevel set using its local mass only -/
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

theorem exit (h : Ready f γ R) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*((∫ y in closedBall v d, f y)/M) ≤ r^3)
    (hz : s * ((1+R)*bracket v) ≤ d)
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
  have hh := local_target h.density hM hs hR hr hu ht γ
  have hi : Expected (spinLaw γ) (knocked M f v s) (∫ x, knocked M f v s x ∂spinLaw γ) :=
    ⟨hj₀,le_rfl⟩
  obtain ⟨hj,he⟩ := partner_volume γ v hm h.density.integrable
  rw [h.density.mass] at he
  have hy := ((hi.scale hc.le).add hp).add hh
  suffices (1:ℝ) ≤ retention R U * (∫ x, knocked M f v s x ∂spinLaw γ) + 1/4 + 1/4 by linarith
  refine he.symm.trans_le ((integral_mono hj hy.integrable ?_).trans hy.le)
  intro x
  dsimp only [Relaxation.weight]
  have hv' := h.density.nonneg (partner v x)
  have hw' := Spread.weight_nonneg γ x
  have ht' : 0 ≤ target M d f v (v+kick s x) :=
    indicator_nonneg (fun _ _ => (gate_mem _ _ _).1) _
  have hi' := knocked_nn h.density M v s x
  by_cases hx : bracket (partner v x) ≤ R
  case neg =>
    have hh' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR.le (le_of_not_ge hx) 2) (mul_nonneg hw' hv')
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (mul_nonneg hc.le hi') ?_) (by positivity)
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith only [hh',show 0 ≤ Spread.weight γ x * (f (partner v x))^3 by positivity]
  rw [target,indicator_of_mem (kick_local hs hR hz hx)]
  refine clip_scalar (hf (partner v x)) (Spread.weight_nonneg γ x) hR hc.le
    (gate_mem M f (v+kick s x)) ?_
  intro _
  refine (Damping.clip_weight h.soft hR v x hx).trans ?_
  unfold retention
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v)
    (show -γ ≤ (3:ℝ) by linarith [h.soft.1])
  rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num,Real.rpow_natCast] at ha
  exact ha.trans (pow_le_pow_left₀ (bracket_pos v).le hv 3)

theorem escaped (h : Ready f γ R) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*((∫ y in closedBall v d, f y)/M) ≤ r^3)
    (hz : s * ((1+R)*bracket v) ≤ d)
    (hi : Integrable (fun x => Superlevel.sample M f s (x,v)) (spinLaw γ)) :
    Superlevel.excess M f v ≤
      2 * retention R (bracket v) * (∫ x, Superlevel.sample M f s (x,v) ∂spinLaw γ) := by
  rw [integral_congr_ae (sample_eq γ M f v s),integral_const_mul]
  by_cases he : Superlevel.excess M f v = 0
  · simp [he]
  have hj : Integrable (knocked M f v s) (spinLaw γ) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr he) _).mp
      (hi.congr (sample_eq γ M f v s))
  linarith only [mul_le_mul_of_nonneg_left
    (exit h hM hs hr hu ht hz (bracket_ge_one v) le_rfl hj) (excess_nn M f v)]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
