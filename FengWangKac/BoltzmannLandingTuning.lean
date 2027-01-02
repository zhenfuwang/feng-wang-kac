import FengWangKac.BoltzmannLandingRemote

/-! # Fitting a family of small scales with arbitrarily little loss -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem fits (hl : 0 < l) (hα : 0 < α) (ha : α ≤ 1/2) (G ν₀ : ℝ) :
    ∃ n : ℕ, ∃ U ≥ (8:ℝ), ∀ᶠ Z : ℝ in atTop,
      Fit n l D G ν₀ (Z^(1-α)) (U*Z^(1-α)) (Z^α) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (3/α))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  obtain ⟨C,hC⟩ := slope_exists n
  let U := max 8 (C*G*8^(1-ν₀)/damp l ν₀)
  have hu : 8 ≤ U := le_max_left _ _
  have hu' : 0 < U := by linarith
  have hd := damp_pos hl ν₀
  refine ⟨n,U,hu,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 1-α)).eventually
      (eventually_ge_atTop (max 32 (cost l D ν₀))),
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 128),
    (tendsto_rpow_atTop (half_pos hα)).eventually (eventually_ge_atTop (4*U))]
    with Z hz hj hA hr
  have hz' : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  obtain ⟨hj₁,hj₂⟩ := max_le_iff.mp hj
  have hj' : 1 ≤ Z^(1-α) := by linarith
  refine ⟨⟨hj₁,mul_le_mul_of_nonneg_right hu (by positivity),C,hC,?_⟩,
    by exact_mod_cast (le_of_lt hn₁),hA,?_,?_,remote_decay hz hu' hr hα hn₂.le,?_⟩
  · rw [show Z^(1-α)/(U*Z^(1-α)) = 1/U by field_simp,← div_eq_mul_one_div]
    exact (div_le_iff₀ hu').mpr ((div_le_iff₀' hd).mp (le_max_right _ _))
  · exact (Real.rpow_le_rpow_of_exponent_le hz' (show α ≤ 1-α by linarith)).trans
      (le_self_pow₀ hj' (by decide))
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr.trans (Real.rpow_le_rpow_of_exponent_le
      hz' (show α/2 ≤ α by linarith))) (by positivity)
  unfold factor
  rw [div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
  nlinarith

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
