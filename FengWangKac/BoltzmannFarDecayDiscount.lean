import FengWangKac.BoltzmannFarDecayShell

/-! # A distance-dependent angular cutoff and its summable cost -/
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

theorem root_scale (hr : 0 < r) (ht : 0 < t) :
    ∃ A > (0:ℝ), A^6*r = t := by
  refine ⟨(t/r)^((6:ℝ)⁻¹),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ t/r)]
  push_cast
  rw [inv_mul_cancel₀ (by norm_num : (6:ℝ) ≠ 0),Real.rpow_one,div_mul_cancel₀ _ hr.ne']

theorem scale_le (hr : 0 < r) (h : 0 ≤ A) (hle : J^6*r ≤ A^6*r) : J ≤ A :=
  le_of_not_gt fun hh => hle.not_gt (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hh h (by norm_num : (6:ℕ) ≠ 0)) hr)

theorem discount (hr : 0 < r) (hJ : 0 < J) (hZ : 0 < Z) (hz : Z^6*r = 1)
    (h : J ≤ Z) (hd : J^6*r ≤ d) (hk : 0 < κ) (he : 6*α = ν₀) :
    ∃ A ≥ J, A ≤ Z ∧ A^6*r ≤ d ∧
      A^(-ν₀)*d^(-κ) ≤ r^α*(d^(-(κ+α))+1) := by
  have hd' := lt_of_lt_of_le (by positivity : 0 < J^6*r) hd
  have hj : J^6*r ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ.le h 6) hr.le).trans_eq hz
  obtain ⟨A,ha,ha'⟩ := root_scale hr (lt_min hd' zero_lt_one)
  refine ⟨A,scale_le hr ha.le ((le_min hd hj).trans_eq ha'.symm),
    scale_le hr hZ.le (ha'.trans_le ((min_le_right _ _).trans_eq hz.symm)),
    ha'.trans_le (min_le_left _ _),?_⟩
  have ht : A^(-ν₀) = r^α*(min d 1)^(-α) := by
    rw [← ha',Real.mul_rpow (by positivity) hr.le,← Real.rpow_natCast_mul ha.le,
      mul_left_comm,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]
    congr 1
    push_cast
    linarith
  rw [ht,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total d 1 with hu|hu
  · rw [min_eq_left hu,← Real.rpow_add hd',show -α + -κ = -(κ+α) by ring]
    exact le_add_of_nonneg_right zero_le_one
  rw [min_eq_right hu,Real.one_rpow,one_mul]
  exact le_add_of_nonneg_of_le (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hk.le))

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
