import FengWangKac.BoltzmannTransversePeakDamping
import FengWangKac.BoltzmannTransversePeakReturn

/-! # A superlinear peak inequality uniform in the kinetic exponent -/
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

theorem peak_drift (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (h : γ₀ ≤ γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ₀ + κ = -ν₀) (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hw : SharpPeak.Band ν₀ (4*M) U j₀) (hn : j₀*3+3 ≤ n)
    (hε : 2*U^3*ε*2^κ ≤ threshold M B κ)
    (hd : 4*b.betaTwo*(SharpCooling.cost γ₀ κ ν₀ B+1)+2 ≤ efficiency M l ν₀ * U^ν₀)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : CriticalBand.Mass f κ B) (hg : Partners f g v (1+‖v‖) M B κ 0)
    (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) (hl : Light f (2*(f v)^(-k₀)) κ ε n) :
    softQ b γ f v ≤ -(f v)^(1+ν₀*k₀) := by
  have hx := bracket_pos v
  have hy := hf.density.pos v
  have hβ := b.second_pos
  have hu := hw.pos
  have h₁ := small_return hg.radius hw hk hk' hn hε (SharpCooling.density hf) hv hl
  let r := (f v)^(-k₀)/(U*bracket v^j₀)
  have hr : 0 < r := by unfold r; positivity
  have hq := (collision hγ hb hf hm hg hr (hw.geometry (bracket_ge_one v) hv hk).1 h₁).trans
    (sub_le_sub le_rfl (absorb hg.radius hb.lower_pos hr hy v ν₀))
  have hs : (4*b.betaTwo*(SharpCooling.cost γ₀ κ ν₀ B+1)+2)*(f v)^(ν₀*k₀) ≤
      efficiency M l ν₀*(r^(-ν₀)/bracket v^3) := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (f v)^(ν₀*k₀))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.coercive (bracket_ge_one v) hy)
      (efficiency_pos hg.radius hb.lower_pos _).le
  have hz := soft_loss h₀ hγ h he hb.exponent.1 hk hk' hf hB hh hm hv
  rw [Real.rpow_add hy,Real.rpow_one]
  linarith only [hq,mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 4*b.betaTwo*f v by positivity),mul_le_mul_of_nonneg_right hs hy.le]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
