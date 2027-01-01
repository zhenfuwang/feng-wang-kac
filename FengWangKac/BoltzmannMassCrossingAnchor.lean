import FengWangKac.BoltzmannMassCrossingStep

/-! # Persistence at the fixed comparison radius by a single moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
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
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized

theorem light_after (hf : Density f) (ha : a ∈ Ioc (0:ℝ) 1)
    (hk : κ ≤ 3) (hε : 0 < ε) (hm : Expected volume (Relaxation.weight (n+1) f) M)
    (hY : 1 ≤ Y) (ht : 2^(n+1)*(2^(n+1)*M) ≤ Y*(ε*a^3))
    (hi : Light g a κ (ε/2) n)
    (h : ∀ x, sample (CapMass.cap a) f x ≤ sample (CapMass.cap a) g x + ε/2*a^3/Y^n) :
    Light f a κ ε n := by
  intro x
  have ha' := ha.1
  have h₀ := zero_lt_one.trans_le hY
  have hu : a^3 ≤ a^κ := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 hk
  rcases le_total (1+‖x‖) Y with hx|hx
  · have hp := mul_le_mul_of_nonneg_left (h x) (by positivity : 0 ≤ (1+‖x‖)^n)
    rw [mul_add] at hp
    have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx n)
      (show 0 ≤ ε/2*a^3/Y^n by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at ht'
    linarith only [hp,hi x,ht',mul_le_mul_of_nonneg_left hu hε.le]
  have h₁ : 1+‖x‖ ≤ 2*bracket x := by linarith only [bracket_ge_one x,norm_le_bracket x]
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ (n+1))
    (CapMass.sample_ball hf ha.1 x) (CapMass.cap_nonneg hf _ _) (by have := bracket_pos x; positivity)
  rw [mul_pow,mul_assoc ((2:ℝ)^(n+1))] at hh
  have hg := hh.trans ((mul_le_mul_of_nonneg_left (WindowMass.moment_ball hf ha hm x)
    (by positivity)).trans ht)
  rw [pow_succ',mul_assoc] at hg
  exact le_of_mul_le_mul_left (hg.trans (mul_le_mul hx
    (mul_le_mul_of_nonneg_left hu hε.le) (by positivity) (by positivity))) (by positivity)

theorem coarse_after (hg : Density g) (ha : 0 < a)
    (hk : κ ≤ 3) (hh : CapMass.Growth g 0 (U-1) κ)
    (h : ∀ r ≥ a, ∀ x, sample (CapMass.cap r) f x ≤ sample (CapMass.cap r) g x + a^3) :
    CapMass.Growth f a U κ := by
  intro r hr hr' hu
  apply CapMass.peak_le
  intro x
  have h₀ : a^3 ≤ r^κ := by
    rw [← Real.rpow_ofNat]
    exact (Real.rpow_le_rpow ha.le hr' (by norm_num : (0:ℝ) ≤ 3)).trans
      (Real.rpow_le_rpow_of_exponent_ge hr hu hk)
  linarith only [h₀,h r hr' x,(CapMass.sample_peak hg hr x).trans (hh r hr hr.le hu)]

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
