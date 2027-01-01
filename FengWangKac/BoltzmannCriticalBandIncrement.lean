import FengWangKac.BoltzmannCriticalBandHigh

/-! # A uniform bound on the pressure increment per dyadic scale -/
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

theorem Mass.increment (hm : Mass f κ K) (hk : 0 < κ) (hr : 0 < r) (y : Velocity) :
    pressure f r κ y - pressure f (2*r) κ y ≤ 2*K*(4:ℝ)^κ := by
  have hf := hm.density
  have hr' : 0 < 4*r := by positivity
  have hi := (cut_int hf hk hr y).sub (cut_int hf hk (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((CapMass.probe_cap hr').int hf y).const_mul (2*r^(-κ)))
    (cut_change hf hk hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk hr y) (cut_int hf hk (show 0 < 2*r by positivity) y),
    integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (hm.cap hr' y) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le, Real.rpow_neg hr.le]
  field_simp

def factor (κ K α : ℝ) := 2*K*(4:ℝ)^κ / (1-((2:ℝ)^α)⁻¹)

theorem factor_pos (hk : 0 < K) (hα : 0 < α) (κ : ℝ) :
    0 < factor κ K α := div_pos (by positivity) (ratio hα)

theorem factor_step (hα : 0 < α) (ha : 0 < a) (hr : 0 < r) (K κ : ℝ) :
    factor κ K α*(a/(2*r))^α + (2*K*(4:ℝ)^κ)*(a/r)^α =
      factor κ K α*(a/r)^α := by
  have h : 2*K*(4:ℝ)^κ = factor κ K α*(1-((2:ℝ)^α)⁻¹) :=
    (div_mul_cancel₀ _ (ratio hα).ne').symm
  rw [h,Real.div_rpow ha.le (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
    Real.div_rpow ha.le hr.le]
  field_simp
  ring

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
