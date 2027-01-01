import FengWangKac.BoltzmannSharpCoolingReturn

/-! # A superlinear drift with the critical smoothing exponent -/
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

def drain (m R l ν₀ : ℝ) := bandCost l 1 ν₀ * damp m R

theorem drain_pos (hm : 0 < m) (hR : 0 < R) (hl : 0 < l) (ν₀ : ℝ) :
    0 < drain m R l ν₀ :=
  mul_pos (bandCost_pos hl zero_lt_one _) (damp_pos hm hR)

theorem drift (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ + κ = -ν₀) (hκ : 0 < κ) (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hw : SharpPeak.Band ν₀ R U j₀) (hn : j₀*3 ≤ n) (hε : 32*U^3*ε*2^κ ≤ m)
    (hd : 4*b.betaTwo*cost γ κ ν₀ B+2 ≤ drain m R l ν₀ * U^ν₀)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : LogMorrey.AllCuts f κ B) (hc : Reserve f m R)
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
  have hz := loss_bound hγ he hb.exponent.1 hκ hk hk' hf hB hh hm hv
  unfold drain at hs
  rw [div_eq_mul_inv] at hs hq
  rw [Real.rpow_add hy,Real.rpow_one]
  linarith only [hq,mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 4*b.betaTwo*f v by positivity),mul_le_mul_of_nonneg_right hs hy.le]

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
