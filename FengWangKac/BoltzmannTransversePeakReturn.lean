import FengWangKac.BoltzmannTransversePeakLoss

/-! # Weighted lightness controls the local mass required for the recoil estimate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}
open Kato Kato.InteriorTrace Frozen Frozen.Portion SharpCooling Relaxation Partial
variable {k₀ : ℝ} {n₂ : ℕ}

theorem small_return (hM : 1 ≤ M) (hw : SharpPeak.Band ν₀ (4*M) U j₀) (hk : 0 < k₀)
    (he : k₀*(3-κ) = 1) (hn : j₀*3+3 ≤ n) (hε : 2*U^3*ε*2^κ ≤ m)
    (hf : Density f) (hv : 1 ≤ f v) (hl : Light f (2*(f v)^(-k₀)) κ ε n) :
    let r := (f v)^(-k₀)/(U*bracket v^j₀)
    (1+‖v‖)^3*Morrey.mass v (region M (1+‖v‖) r) f ≤ m*f v*r^3 := by
  intro r
  have hb := bracket_pos v
  have hu := hw.pos
  have hy := zero_lt_one.trans_le hv
  have hr : 0 < 2*(f v)^(-k₀) := by positivity
  have hv₁ : 1+‖v‖ ≤ 2*bracket v := by linarith only [norm_le_bracket v,bracket_ge_one v]
  have hh : 8*(M*(1+‖v‖)) ≤ span (4*M)*bracket v := by
    unfold span
    linarith only [mul_le_mul_of_nonneg_left hv₁ (by positivity : 0 ≤ M),hb]
  have hh' : region M (1+‖v‖) r ≤ (f v)^(-k₀) :=
    (mul_le_mul_of_nonneg_right hh (by unfold r; positivity : 0 ≤ r)).trans
      (hw.geometry (bracket_ge_one v) hv hk).2
  have hm : Morrey.mass v (region M (1+‖v‖) r) f ≤
      2 * sample (CapMass.cap (2*(f v)^(-k₀))) f v := by
    rw [Morrey.mass,localPart,integral_indicator measurableSet_closedBall]
    exact returned hf hr (mul_le_mul_of_nonneg_left hh' (by norm_num)) v
  have hs : 0 ≤ sample (CapMass.cap (2*(f v)^(-k₀))) f v :=
    integral_nonneg fun _ => mul_nonneg (CapMass.cap_mem _ _).1 (hf.nonneg _)
  have hb' : bracket v ≤ 1+‖v‖ := by nlinarith [bracket_sq v,norm_nonneg v]
  have ht : bracket v^(j₀*3)*(1+‖v‖)^3 ≤ (1+‖v‖)^n := by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hb' (j₀*3))
      (by positivity : 0 ≤ (1+‖v‖)^3)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hn
  have h₁ : bracket v^(j₀*3)*(1+‖v‖)^3*Morrey.mass v (region M (1+‖v‖) r) f ≤
      2*(ε*(2*(f v)^(-k₀))^κ) := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ bracket v^(j₀*3)*(1+‖v‖)^3)).trans
    ((mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num) hs)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hl v) (by norm_num)))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)] at h₁
  unfold r
  rw [div_pow,← mul_div_assoc (m*f v),le_div_iff₀ (by positivity),mul_pow,← pow_mul,
    mul_assoc m,SharpCooling.balance hy he]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ U^3),
    mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ ((f v)^(-k₀))^κ)]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
