import FengWangKac.BoltzmannFreeConeSum

/-! # Growth of peak masses from strictly coarser radii -/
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
namespace FreeCone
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


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

def speed (γ G κ α : ℝ) :=
  CapMass.nearCost γ G * ((16:ℝ)^6)^6 * ((2:ℝ)^(κ+α))^2 +
    cost G * 2^(κ+α) * toll 1 (κ+α) α

theorem speed_pos (hγ : VerySoft γ) (hG : 0 < G) (hα : 0 < α) (κ : ℝ) :
    0 < speed γ G κ α := by
  have := nearCost_nonneg hγ hG.le
  have := cost_pos hG
  have := toll_pos le_rfl hα (κ+α)
  unfold speed
  positivity

theorem speed_bound (hg : Charges b ν₀ G) (hu : ν₀ < 1) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) (hk : 0 < κ) (ha : 6*(α+α) = ν₀)
    (hs : 16^6*r ≤ 1) (hW : 1 ≤ W)
    (hP : CapMass.Growth f (2*r) (W*r^(-α)) (κ+α))
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.motion b γ f x r ≤ speed γ G κ α * W^2 * r^κ := by
  have hZ : sample (CapMass.cap r) f x ≤ 2^(κ+α)*W*r^κ := by
    refine ((sample_peak hf hr x).trans ((peak_mono hf hr (by linarith : r ≤ 2*r)).trans
      (hP _ (by positivity) le_rfl (by linarith)))).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      show r^(κ+α) = r^κ*r^α from Real.rpow_add hr κ α,Real.rpow_neg hr.le]
    field_simp
  have hG := zero_lt_one.trans_le hg.size
  have hα : 0 < α := by linarith
  have hl := CapMass.local_bound hi hf hg hγ hx hr (by norm_num : (4:ℝ) ≤ 16^6)
  have hc := nearCost_nonneg hγ hG.le
  have hn := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hl.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (CapMass.cap_nonneg hf _ _) hZ 2)
      (by positivity)))) (show 0 ≤ r^ν₀ by positivity)
  have ht := toll_pos (le_refl 1) hα (κ+α)
  have hq := (remote_sum hg hu hν hγ hf hr hx he hk ha rfl hs hW hP hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (cost_pos hG).le) (by positivity))
  have hp : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  rw [split_motion hi (16^6),mul_add]
  refine (add_le_add hn hq).trans_eq ?_
  unfold speed
  linear_combination (CapMass.nearCost γ G * ((16:ℝ)^6)^6 * ((2:ℝ)^(κ+α))^2 * W^2 * r^κ) * hp

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
