import FengWangKac.BoltzmannThermalCoolingBand
import FengWangKac.BoltzmannThermalCoolingLoss

/-! # A strictly negative superlinear drift at every sufficiently high peak -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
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
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem drift (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hw : SharpPeak.Band ν₀ R U j₀) (hR : 0 < R)
    (hP : 3 < P) (hk : 0 < k₀)
    (hn : n = j₀*3*(n₀+1)) (ha : 0 < α) (hh : α ≤ (3-3/P-α)*n₀)
    (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hf : LogSlice f c C a A L) (hd : Decay f P X)
    (hm : Expected volume (Relaxation.weight n f) B) (hv : 1 ≤ f v)
    (he : 64*R*U^3*factor n B X*(f v)^(-k₀*α) ≤ 1*(f v)^(1-3*k₀))
    (hK : Prices γ P (Morrey.price γ+2) K)
    (hl : 4*b.betaTwo*K*X^(index γ)*(f v)^(exponent γ P) ≤ 2*(f v)^(ν₀*k₀))
    (hc : Cuts B B₃ R U₁) (ha' : 4 ≤ drain R l ν₀*U^ν₀)
    (h₂ : Expected volume (Relaxation.weight 2 f) B)
    (h₃ : Expected volume (fun v => f v^3) B₃)
    (hmax : ∀ w, f w ≤ f v) :
    softQ b γ f v ≤ -(f v)^(1+ν₀*k₀) := by
  have hx := bracket_pos v
  have hy := hf.density.pos v
  have hβ := b.second_pos
  have hu := hw.pos
  have h₁ := small_return hw hR hP hk hn ha hh hX hB hf hd hm hv he
  let r := (f v)^(-k₀)/(U*bracket v^j₀)
  have hr : 0 < r := by unfold r; positivity
  have hq := Morrey.collision hc hγ hb hf hmax h₂ h₃ hr h₁
    (hw.geometry (bracket_ge_one v) hv hk).1
  have hs : 4*(f v)^(ν₀*k₀) ≤ drain R l ν₀*(r^(-ν₀)/bracket v^3) := by
    refine (mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (f v)^(ν₀*k₀))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.coercive (bracket_ge_one v) hy)
      (drain_pos hR hb.lower_pos _).le
  have hz := loss_bound hK hγ hP hf hX hd hmax
  unfold rate at hz
  unfold drain at hs
  rw [div_eq_mul_inv] at hs hq
  rw [Real.rpow_add hy,Real.rpow_one]
  linarith only [hq,mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 4*b.betaTwo*f v by positivity),mul_le_mul_of_nonneg_right hl hy.le,
    mul_le_mul_of_nonneg_right hs hy.le]

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
