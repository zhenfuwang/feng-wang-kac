import FengWangKac.BoltzmannFarDecayThreshold

/-! # Superlinear cooling at large maxima under the critical ball estimate -/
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
namespace FarDecay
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

theorem loss_bound (hγ : VerySoft γ) (he : γ + κ = -ν₀) (hν : 0 < ν₀)
    (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : CriticalBand.Mass f κ B) (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) :
    loss γ f v ≤ SharpCooling.cost γ κ ν₀ B * (f v)^(ν₀*k₀) := by
  have hp := hf.density.pos v
  have hr : 0 < (f v)^(-k₀) := by positivity
  have h₂ := Morrey.loss_estimate hγ he hν hf.density hf.continuous zero_lt_one
    (zero_le_one.trans hB) (v := v) (fun t ht _ => by
      rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall]
      exact hh.ball t ht v) hr hm
  have h₃ := Morrey.compress hν he (le_refl 1) (zero_lt_one.trans_le hB) hr (M := f v) (d := 1)
    (by simpa using SharpCooling.balance hp hk')
  rw [one_pow,div_one,one_mul,one_pow,div_one] at h₃
  refine h₂.trans ((add_le_add h₃ le_rfl).trans ?_)
  rw [← Real.rpow_mul hp.le,show -k₀ * -ν₀ = ν₀*k₀ by ring,SharpCooling.cost,add_mul _ (((1:ℝ)/2)^γ)]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity : 0 ≤ ((1:ℝ)/2)^γ)
    (Real.one_le_rpow hv (mul_pos hν hk).le))

theorem drift (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ + κ = -ν₀) (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hw : SharpPeak.Band ν₀ R U j₀) (hn : j₀*3 ≤ n) (hε : 32*U^3*ε*2^κ ≤ m)
    (hd : 4*b.betaTwo*SharpCooling.cost γ κ ν₀ B+2 ≤ drain m R l ν₀ * U^ν₀)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : CriticalBand.Mass f κ B) (hc : Reserve f m R)
    (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) (hl : Light f (2*(f v)^(-k₀)) κ ε n) :
    softQ b γ f v ≤ -(f v)^(1+ν₀*k₀) := by
  have hx := bracket_pos v
  have hy := hf.density.pos v
  have hβ := b.second_pos
  have hu := hw.pos
  have h₁ := small_return hw hk hk' hn hε (density hf) hv hl
  let r := (f v)^(-k₀)/(U*bracket v^j₀)
  have hr : 0 < r := by unfold r; positivity
  have hq := collision hc hγ hb hf hm hr h₁ (hw.geometry (bracket_ge_one v) hv hk).1
  have hs : (4*b.betaTwo*cost γ κ ν₀ B+2)*(f v)^(ν₀*k₀) ≤
      drain m R l ν₀*(r^(-ν₀)/bracket v^3) := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (f v)^(ν₀*k₀))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.coercive (bracket_ge_one v) hy)
      (drain_pos hc.floor hc.radius hb.lower_pos _).le
  have hz := loss_bound hγ he hb.exponent.1 hk hk' hf hB hh hm hv
  unfold SharpCooling.drain at hs
  rw [div_eq_mul_inv] at hs hq
  rw [Real.rpow_add hy,Real.rpow_one]
  linarith only [hq,mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 4*b.betaTwo*f v by positivity),mul_le_mul_of_nonneg_right hs hy.le]

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
