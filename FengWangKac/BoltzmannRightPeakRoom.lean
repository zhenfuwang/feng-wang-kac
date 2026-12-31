import FengWangKac.BoltzmannRightPeakRatio

/-! # A large normalized mass leaves enough time for comparison -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem room (P₂ : Powers γ ν₀ A) (hK : 0 < K)
    (ht : t ∈ Ico s T) (hr : 0 < r) (hx : X ∈ Icc (0:ℝ) 1)
    (hm : threshold A s T K < ratio P₂ ρ T t r X) :
    0 < X ∧ r < 1 ∧ 2*(K*(r/X)^A) ≤ T-t := by
  have hi := duration_pos ht.2 A
  have hd := duration_pos (ht.1.trans_lt ht.2) A
  have hp := (lt_div_iff₀ (by positivity : 0 < (max ρ r)^P₂.p)).mp hm
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_max_left (duration A T s) ((2*K)^(A⁻¹))) (by positivity)) hp
  have hX : 0 < X := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hh) hi.le
  have hu : r < 1 := by
    by_contra! hu
    have h₁ := Real.one_le_rpow (hu.trans (le_max_right ρ r)) P₂.ppos.le
    exact hh.not_ge (((mul_le_of_le_one_right hi.le hx.2).trans
      (duration_mono P₂.pos ht.2 ht.1)).trans (le_mul_of_one_le_right hd.le h₁))
  have h₁ : r ≤ (max ρ r)^P₂.p := by
    refine le_trans ?_ (Real.rpow_le_rpow hr.le (le_max_right _ _) P₂.ppos.le)
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hu.le P₂.psub.le
  have h₂ : (2*K)^(A⁻¹)*(r/X) ≤ duration A T t := by
    rw [← mul_div_assoc,div_le_iff₀ hX]
    exact (mul_le_mul (le_max_right _ _) h₁ hr.le
      (threshold_pos (ht.1.trans_lt ht.2) A K).le).trans hp.le
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ P₂.pos.le
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_inv_rpow
    (by positivity) P₂.pos.ne',duration_pow P₂.pos ht.2,mul_assoc] at h₃
  exact ⟨hX,hu,h₃⟩

theorem duration_le (ha : 0 < A) (ht : t < T) (hy : 2*(τ-t) ≤ T-t) :
    τ < T ∧ duration A T t ≤ (2:ℝ)^(A⁻¹)*duration A T τ := by
  have hh : τ < T := by linarith
  refine ⟨hh,?_⟩
  unfold duration
  rw [← Real.mul_rpow (by norm_num) (sub_pos.mpr hh).le]
  exact Real.rpow_le_rpow (sub_pos.mpr ht).le (by linarith) (by positivity)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
