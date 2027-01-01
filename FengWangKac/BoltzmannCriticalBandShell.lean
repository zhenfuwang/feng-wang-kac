import FengWangKac.BoltzmannCriticalBandComparison
import FengWangKac.BoltzmannFocusCharge

/-! # The oscillation of the pressure contributed by an annular scale -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem shell (hf : Density f) (hg : Density g) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (hr : 0 < r) (hQ : 1 ≤ Q) (hn : 3 ≤ n) (h : Oscillation f g n κ ν₀ Q D r y) :
    pressure f r κ y - pressure f (2*r) κ y ≤
      2*price n Q*(softened g r κ y - softened g (2*r) κ y) +
        2*r^(-κ)*(D*(4*r)^κ/(4*r)^ν₀) := by
  have hk' : 0 < κ := by linarith
  have hq := zero_lt_one.trans_le hQ
  have hr' : 0 < 4*r := by positivity
  have hn' : 1 ≤ n := by omega
  have hi := (cut_int hf hk' hr y).sub (cut_int hf hk' (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((CapMass.probe_cap hr').int hf y).const_mul (2*r^(-κ)))
    (cut_change hf hk' hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk' hr y) (cut_int hf hk' (show 0 < 2*r by positivity) y),
    integral_const_mul] at hh
  have h₁ := (centered hf (mul_pos hq hr') hr' hn' y).trans ((h (4*r) (by linarith)).trans
    (add_le_add (compare_max hg hr' hQ hn' y) le_rfl))
  refine hh.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  unfold price
  linarith only [mul_le_mul_of_nonneg_left (scale_charge hg hr hk hu hn y)
    (show 0 ≤ (Q^2)^n by positivity)]

theorem scaled_error (hr : 0 < r) (κ ν₀ D : ℝ) :
    2*r^(-κ)*(D*(4*r)^κ/(4*r)^ν₀) = (2*4^κ/4^ν₀)*D/r^ν₀ := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,Real.rpow_neg hr.le]
  field_simp

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
