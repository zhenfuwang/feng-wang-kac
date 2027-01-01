import FengWangKac.BoltzmannSharpCoolingLoss
import FengWangKac.BoltzmannSharpPeakBand
import FengWangKac.BoltzmannFocusNear

/-! # Preventing return into the maximizing region at the critical scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Partial
variable {j₀ : ℕ} {k₀ : ℝ}

theorem small_return (hw : SharpPeak.Band ν₀ R U j₀) (hk : 0 < k₀)
    (he : k₀*(3-κ) = 1) (hn : j₀*3 ≤ n) (hε : 32*U^3*ε*2^κ ≤ m)
    (hf : Density f) (hv : 1 ≤ f v) (hl : Light f (2*(f v)^(-k₀)) κ ε n) :
    let r := (f v)^(-k₀)/(U*bracket v^j₀)
    16*Morrey.mass v (span R*bracket v*r) f ≤ m*f v*r^3 := by
  intro r
  have hb := bracket_pos v
  have hu := hw.pos
  have hy := zero_lt_one.trans_le hv
  have hr : 0 < 2*(f v)^(-k₀) := by positivity
  have hm : Morrey.mass v (span R*bracket v*r) f ≤
      2 * sample (CapMass.cap (2*(f v)^(-k₀))) f v := by
    rw [Morrey.mass,localPart,integral_indicator measurableSet_closedBall]
    exact returned hf hr (mul_le_mul_of_nonneg_left (hw.geometry (bracket_ge_one v) hv hk).2 (by norm_num)) v
  have hs : 0 ≤ sample (CapMass.cap (2*(f v)^(-k₀))) f v :=
    integral_nonneg fun _ => mul_nonneg (CapMass.cap_mem _ _).1 (hf.nonneg _)
  have hb' : bracket v ≤ 1+‖v‖ := by nlinarith [bracket_sq v,norm_nonneg v]
  have ht := (pow_le_pow_right₀ (bracket_ge_one v) hn).trans (pow_le_pow_left₀ hb.le hb' n)
  have h₁ : bracket v^(j₀*3)*Morrey.mass v (span R*bracket v*r) f ≤
      2*(ε*(2*(f v)^(-k₀))^κ) := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ bracket v^(j₀*3))).trans
    ((mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num) hs)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hl v) (by norm_num)))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at h₁
  unfold r
  rw [div_pow,← mul_div_assoc (m*f v),le_div_iff₀ (by positivity),mul_pow,← pow_mul,
    mul_assoc m,balance hy he]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 16*U^3),
    mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ ((f v)^(-k₀))^κ)]

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
