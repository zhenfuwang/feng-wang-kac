import FengWangKac.BoltzmannLogMorreyPlan

/-! # The starting radius controls all caps outside the adaptive regime -/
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

theorem larger (hf : Density f) (hk : 0 < κ) (hr : r ∈ Ioc (0:ℝ) a)
    (hU : 1 ≤ U) (hQ : 1 ≤ Q) (hR : 2 ≤ R)
    (hprice : (size U y)^(-p₁) ≤ (size U y)^(-s)*(Q*R)^(-κ))
    (hbase : sample (CapMass.cap a) f y ≤ (size U y)^(-p₁)*a^κ)
    (h : a ≤ Q*(R*r)) :
    sample (CapMass.cap r) f y ≤ (size U y)^(-s)*r^κ := by
  have hu := size_pos hU y
  have hq := zero_lt_one.trans_le hQ
  have hR' : 0 < R := by linarith
  have ha := hr.1.trans_le hr.2
  refine (CapMass.sample_mono hf hr.1 hr.2 y).trans (hbase.trans ?_)
  refine (mul_le_mul hprice (Real.rpow_le_rpow ha.le h hk.le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_assoc Q,Real.mul_rpow (mul_pos hq hR').le hr.1.le,
    mul_assoc _ ((Q*R)^(-κ)),← mul_assoc ((Q*R)^(-κ)),← Real.rpow_add (mul_pos hq hR'),neg_add_cancel,
    Real.rpow_zero,one_mul]

theorem initial (hf : Density f) (hU : 1 ≤ U) (hs : 0 < s) (hn : s ≤ n₁)
    (hh : Light f r κ (U^(-s)/2) n₁)
    (hslow : (size U z)^(-s) ≤ 2*(size U y)^(-s)) (hr : 0 < r) :
    sample (CapMass.cap r) f z ≤ (size U y)^(-s)*r^κ := by
  have hd := zero_lt_one.trans_le hU
  have h₂ : size U z ≤ U*(1+‖z‖) := by
    rw [size,mul_add,mul_one]
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hU)
  have hp := (Real.rpow_le_rpow (size_pos hU z).le h₂ hs.le).trans
    ((Real.mul_rpow hd.le (by positivity : 0 ≤ 1+‖z‖)).trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (norm_nonneg z)) hn) (by positivity)))
  rw [Real.rpow_natCast] at hp
  have h₃ := (mul_le_mul_of_nonneg_right hp (CapMass.cap_nonneg hf r z))
  rw [mul_assoc] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (hh z) (Real.rpow_nonneg hd.le _))
  rw [← mul_assoc,← mul_div_assoc,← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero] at h₄
  have hh' := (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (size_pos hU z) s)).mpr h₄
  rw [← Real.rpow_neg (size_pos hU z).le] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_right hslow (Real.rpow_nonneg hr.le κ)]

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
