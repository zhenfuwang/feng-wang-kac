import FengWangKac.BoltzmannLogMorreyWeight

/-! # Entry and exit estimates for the velocity weight -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

theorem entry (hD : 1 ≤ D) (hs : 0 < s) (hn : s ≤ n)
    (hy : Light f r κ (D^(-s)) n) (hf : Density f) (y : Velocity) :
    sample (CapMass.cap r) f y ≤ (size D y)^(-s)*r^κ := by
  have h₀ := zero_lt_one.trans_le hD
  have he : size D y ≤ D*(1+‖y‖) := by
    rw [size,mul_add,mul_one]
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hD)
  have hv : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp := (Real.rpow_le_rpow (size_pos hD y).le he hs.le).trans
    ((Real.mul_rpow h₀.le (zero_le_one.trans hv)).trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv hn) (by positivity)))
  rw [Real.rpow_natCast] at hp
  rw [Real.rpow_neg (size_pos hD y).le,le_inv_mul_iff₀ (Real.rpow_pos_of_pos (size_pos hD y) s)]
  refine (mul_le_mul_of_nonneg_right hp (CapMass.cap_nonneg hf _ _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hy y) (by positivity : 0 ≤ D^s)).trans_eq ?_
  rw [← mul_assoc,← Real.rpow_add h₀,add_neg_cancel,Real.rpow_zero,one_mul]

theorem exit_weight (hD : 1 ≤ D) (hs : (n:ℝ) < s) (hr : 0 < r)
    (hsmall : D^((n:ℝ)-s) ≤ ε) (hf : Density f)
    (h : ∀ y, sample (CapMass.cap r) f y ≤ (size D y)^(-s)*r^κ) :
    Light f r κ ε n := by
  intro y
  have hd := zero_lt_one.trans_le hD
  have h₁ : 1+‖y‖ ≤ size D y := add_le_add hD le_rfl
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n) (h y)
    (CapMass.cap_nonneg hf _ _) (pow_nonneg (size_pos hD _).le _)).trans ?_
  rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add (size_pos hD y),← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_nonpos hd (size_ge D y) (sub_nonpos.mpr hs.le)).trans hsmall)
    (by positivity)

theorem descend {E : ℝ → Prop} (a : ℝ)
    (h : ∀ r ∈ Ioc (0:ℝ) a, (∀ s ∈ Icc (2*r) a, E s) → E r) :
    ∀ r ∈ Ioc (0:ℝ) a, E r := by
  have step (n : ℕ) : ∀ r ∈ Ioc (0:ℝ) a, a < 2^n*r → E r := by
    induction n with
    | zero =>
      intro r hr h'
      rw [pow_zero,one_mul] at h'
      exact (h'.not_ge hr.2).elim
    | succ n ih =>
      intro r hr h'
      refine h r hr fun s hs => ih s ⟨by linarith [hr.1,hs.1],hs.2⟩ ?_
      rw [pow_succ,mul_assoc] at h'
      exact h'.trans_le (mul_le_mul_of_nonneg_left hs.1 (by positivity))
  intro r hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a/r) (by norm_num : (1:ℝ) < 2)
  exact step n r hr ((div_lt_iff₀ hr.1).mp hn)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
