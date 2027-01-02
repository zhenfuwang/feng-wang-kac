import FengWangKac.BoltzmannLandingCompare

/-! # Controlling the loss remaining after reserving the incoming flux -/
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

def arrival (b : Angular) (γ : ℝ) (x : Velocity) (R q : ℝ) (p : Pair) :=
  spd p ^ γ * ∫ σ, entry b x R (q/spd p) p σ ∂surface

theorem arrival_nonneg (b : Angular) (γ : ℝ) (x : Velocity) (R q : ℝ) (p : Pair) :
    0 ≤ arrival b γ x R q p := mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
      (integral_nonneg (entry_nonneg _ _ _ _ _))

def diff (b : Angular) (γ : ℝ) (x : Velocity) (R q : ℝ) (p : Pair) (σ : Direction) :=
  spd p ^ γ * entry b x R (q/spd p) p σ - LocalMass.action b γ (CapMass.cap R) x p σ

theorem difference (hg : Charges b ν₀ G) (hR : 0 < R) (hq : 0 < q) (hd : 0 < spd p) :
    Integrable (diff b γ x R q p) surface ∧
    (∫ σ, diff b γ x R q p σ ∂surface) =
      arrival b γ x R q p - effect b γ (CapMass.cap R) x p := by
  have h₁ := (entry_int hg hR (div_pos hq hd) x p).const_mul (spd p ^ γ)
  have h₂ := hg.action_int (probe_cap hR) γ x p
  refine ⟨h₁.sub h₂,?_⟩
  unfold diff
  rw [integral_sub h₁ h₂,integral_const_mul]
  rfl

theorem full_loss (b : Angular) (γ : ℝ) (x : Velocity) (R q : ℝ) (p : Pair)
    (σ : Direction) :
    diff b γ x R q p σ ≤ spd p^γ * (b (dot (incoming p) σ) * CapMass.cap R (p.1-x)) := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (wide_le b (incoming p) (q/spd p) σ)
      (show 0 ≤ gain (CapMass.cap R) x p σ from (cap_mem _ _).1))
    (Real.rpow_nonneg (speed_nonneg p) γ)
  unfold diff entry LocalMass.action LocalMass.swing LocalMass.move
  linarith only [hh]

theorem diff_le (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ R) (hd : 0 < spd p)
    (b : Angular) (x : Velocity) (γ : ℝ) (σ : Direction) :
    diff b γ x R q p σ ≤ spd p^(γ+1)/q * (b (dot (incoming p) σ) *
      min (bend (incoming p) σ) (q/spd p)) := by
  have h₁ := (full_loss b γ x R q p σ).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (b.nonneg _) (cap_mem _ _).2) (by positivity))
  rcases le_total (q/spd p) (bend (incoming p) σ) with h|h
  · rw [min_eq_right h,Real.rpow_add_one hd.ne']
    exact h₁.trans_eq (by field_simp)
  have hh := swing_bound (probe_cap hR) x p σ γ
  rw [LocalMass.fee] at hh
  have hi := (neg_le_abs _).trans (hh.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hq hq') (bend_nn _ _)))
  rw [min_eq_left h,diff,entry,wide,if_neg (not_lt.mpr h),zero_mul,mul_zero,
    zero_sub,LocalMass.action,← mul_neg,mul_left_comm (spd p ^ _ / q)]
  exact mul_le_mul_of_nonneg_left hi (b.nonneg _)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
