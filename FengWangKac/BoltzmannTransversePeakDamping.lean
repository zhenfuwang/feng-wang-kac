import FengWangKac.BoltzmannTransversePeakLoss

/-! # Removing the velocity dependence from the dissipative constant -/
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

def efficiency (M l ν₀ : ℝ) := bandCost l 1 ν₀ / (8*(2*M)^3)

theorem efficiency_pos (hM : 1 ≤ M) (hl : 0 < l) (ν₀ : ℝ) : 0 < efficiency M l ν₀ :=
  div_pos (bandCost_pos hl one_pos ν₀) (by positivity)

theorem absorb (hM : 1 ≤ M) (hl : 0 < l) (hr : 0 < r) (hF : 0 < F) (v : Velocity) (ν₀ : ℝ) :
    efficiency M l ν₀*(r^(-ν₀)/bracket v^3)*F ≤
      (bandCost l 1 ν₀ * r^(-ν₀) / 2) * (F/4/(M*(1+‖v‖))^3) := by
  have h := bandCost_pos hl one_pos ν₀
  have hp := bracket_pos v
  have hx : M*(1+‖v‖) ≤ 2*M*bracket v := by
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [norm_le_bracket v,bracket_ge_one v])
      (zero_le_one.trans hM)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ F/4) (by positivity) (pow_le_pow_left₀ (by positivity) hx 3))
    (by positivity : 0 ≤ bandCost l 1 ν₀ * r^(-ν₀) / 2))
  unfold efficiency
  field_simp
  norm_num

theorem soft_loss (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (h : γ₀ ≤ γ)
    (he : γ₀ + κ = -ν₀) (hν : 0 < ν₀) (hk : 0 < k₀) (hk' : k₀*(3-κ) = 1)
    (hf : LogSlice f c C a A L) (hB : 1 ≤ B)
    (hh : CriticalBand.Mass f κ B) (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) :
    loss γ f v ≤ (SharpCooling.cost γ₀ κ ν₀ B+1) * (f v)^(ν₀*k₀) := by
  rw [add_mul,one_mul]
  exact (compare_loss h₀ hγ h hf hm).trans (add_le_add
    (FarDecay.loss_bound h₀ he hν hk hk' hf hB hh hm hv)
    (Real.one_le_rpow hv (mul_pos hν hk).le))

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
