import FengWangKac.BoltzmannCriticalTail

/-! # From a strict Lebesgue exponent to weighted tail control -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

theorem interpolate (hf : PositiveDensity f) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : χ ≤ (k:ℝ)*s) (η : ℝ) (v : Velocity) :
    weighted χ (s+η*(1-s)) f v ≤ Relaxation.weight k f v + f v^η := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hh := blend (weight_nonneg hf k v) (Real.rpow_nonneg hp.le η) hs
  rw [Relaxation.weight,Real.mul_rpow (pow_nonneg hv.le _) hp.le,
    ← Real.rpow_natCast,← Real.rpow_mul hv.le,mul_assoc,
    ← Real.rpow_mul hp.le,← Real.rpow_add hp] at hh
  rw [Real.rpow_natCast] at hh
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hk)
    (Real.rpow_nonneg hp.le _)).trans hh

theorem truncate (hf : PositiveDensity f) (hL : 0 < L) (hδ : 0 < δ) (χ ρ : ℝ)
    (v : Velocity) :
    high χ ρ L f v ≤ (L^δ)⁻¹ * weighted (χ+3*δ) (ρ+δ) f v := by
  have hp := hf.pos v
  have hv := bracket_pos v
  by_cases hh : L ≤ bracket v^3 * f v
  · rw [high,indicator_of_mem (show v ∈ {w | L ≤ bracket w^3 * f w} from hh),
      le_inv_mul_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hL.le hh hδ.le) (weighted_nonneg hf χ ρ v)).trans_eq ?_
    rw [weighted,weighted,Real.rpow_add hp,Real.rpow_add hv,
      Real.mul_rpow (by positivity) hp.le,← Real.rpow_natCast,← Real.rpow_mul hv.le]
    push_cast
    ring
  rw [high,indicator_of_notMem (show v ∉ {w | L ≤ bracket w^3 * f w} from hh)]
  exact mul_nonneg (by positivity) (weighted_nonneg hf _ _ _)

theorem select_exponents (hρ : 1 < ρ) (hη : ρ < η) :
    ∃ δ > 0, ∃ s ∈ Ioc (0:ℝ) 1, ρ+δ = s+η*(1-s) := by
  have hp : 0 < η - 1 := by linarith
  refine ⟨(η-ρ)/2,by linarith,(η-ρ)/2/(η-1),
    ⟨by have := sub_pos.mpr hη; positivity,(div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem select_level (hδ : 0 < δ) (hε : 0 < ε) (K : ℝ) :
    ∃ L > 0, (L^δ)⁻¹*K ≤ ε := by
  obtain ⟨L,hL,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (K/ε)))).exists
  refine ⟨L,hL,?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (div_le_iff₀ hε).mp hh

end Critical
end Continuation
end FengWangKac.Boltzmann
