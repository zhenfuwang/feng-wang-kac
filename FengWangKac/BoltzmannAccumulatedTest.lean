import FengWangKac.BoltzmannAccumulatedPrice

/-! # The logarithmic budget implies every intermediate exterior excess test -/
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

namespace FrameData

variable (D₃ : FrameData b u γ ν₀ l κ j Q R C η δ T H h U X)
include D₃

theorem test (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : e = ν₀/h) (hc : c = H*η^e) (hQ : Q = P+3) (hA : 0 < A)
    (hF : Covers u γ j ν₀ T (H*ratio h ν₀) a F₁)
    (hu : U ≤ U₀) (hx : c*X ≤ A*U₀) (ha : a ≤ rad η h (U₀^d))
    (hc₀ : toll b Q C δ*(∫ y in (0:ℝ)..T, F₁ y) ≤ log U₀)
    (hM : M ∈ Ico U₀ (U₀^d)) (hV : V₀ ∈ Ico 1 (M^(3*j)⁻¹)) :
    CriticalWindow.test u (T-c/M^e) T P e j A M V₀ := by
  have hp := D₃.params.level
  have hi := D₃.delay
  have hh : 0 < c := hc.symm ▸ mul_pos hi (Real.rpow_pos_of_pos hp _)
  have hU := one_pos.trans_le (D₃.base.trans hu)
  have hm := hU.trans_le hM.1
  have hz (t : ℝ) := D₃.uniform_level (t := t) hl hb hF hm
    (ha.trans (rad_mono hp D₃.order hm hM.2.le)) hU hc₀
  simp only [critical_edge hm hp he,← hc] at hz
  have hs := (D₃.start M (hu.trans hM.1)).trans
    (WindowMass.gap hm D₃.order D₃.exponent hp hi T).le
  rw [critical_edge hm hp he,← hc] at hs
  have hj := one_pos.trans_le D₃.params.weight
  refine le_trans ?_ (decay_price hA hU hM.1 hx hj hV hQ e)
  have ht : T-c/M^e ≤ T := sub_le_self _ (by positivity)
  have h₁ := (CriticalWindow.continuous hl hm V₀).intervalIntegrable (μ := volume) (T-c/M^e) T
  refine (intervalIntegral.integral_mono_on_of_le_Ioo ht h₁
    (intervalIntegrable_const (c := X*U₀*M^(1-Q))) ?_).trans_eq ?_
  swap
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel]
  intro t ht'
  have ht₀ := hs.trans ht'.1.le
  have hf := hl.density _ ht₀
  rw [CriticalWindow.exterior,max_eq_right ht₀,CriticalTail.remainder]
  refine le_trans ?_ (hz t ⟨ht₀,ht'.2⟩ ht'.1.le)
  exact integral_mono (CriticalTail.outer_int hf hm V₀) (excess_int hf hm.le)
    (fun v => indicator_le_self' (fun _ _ => excess_nn _ _ _) v)

end FrameData

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
