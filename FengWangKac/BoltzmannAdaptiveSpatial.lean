import FengWangKac.BoltzmannAdaptiveCone

/-! # Truncated growth and the pressure cost of moving the center -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem Growth.increment (hm : Growth f κ K r) (hk : 0 < κ) (hr : 0 < r) (y : Velocity) :
    pressure f r κ y - pressure f (2*r) κ y ≤ 2*K*(4:ℝ)^κ := by
  have hf := hm.density
  have hr' : 0 < 4*r := by positivity
  have hi := (cut_int hf hk hr y).sub (cut_int hf hk (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((CapMass.probe_cap hr').int hf y).const_mul (2*r^(-κ)))
    (cut_change hf hk hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk hr y) (cut_int hf hk (show 0 < 2*r by positivity) y),
    integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left ((hm.above (by linarith : r ≤ 4*r)).cap hr' y) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le, Real.rpow_neg hr.le]
  field_simp

theorem Growth.radius (hm : Growth f κ K r) (hk : 0 < κ) (hα : 0 < α) (hr : 0 < r)
    (ha : 0 < a) (y : Velocity) :
    pressure f r κ y ≤ pressure f a κ y + factor κ K α*(a/r)^α := by
  have hK := hm.pos
  have hc := factor_pos hK hα κ
  obtain ⟨m,hm'⟩ := pow_unbounded_of_one_lt (a/r) (by norm_num : (1:ℝ) < 2)
  have h : a ≤ 2^m*r := (div_le_iff₀ hr).mp hm'.le
  clear hm'
  induction m generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact (decreasing hm.density hk ha h y).trans (le_add_of_nonneg_right (by positivity))
  | succ m ih =>
    rcases le_total a r with h'|h'
    · exact (decreasing hm.density hk ha h' y).trans (le_add_of_nonneg_right (by positivity))
    rw [pow_succ,mul_assoc] at h
    have h₁ := ih (hm.above (by linarith : r ≤ 2*r)) (show 0 < 2*r by positivity) h
    have h₂ := (hm.increment hk hr y).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow ((one_le_div hr).mpr h') hα.le))
    linarith only [h₁,h₂,factor_step hα ha hr K κ]

theorem Growth.spatial (hm : Growth f κ K r) (hk : 0 < κ) (hα : 0 < α) (hr : 0 < r)
    (hR : 1 ≤ R) (hy : pressure f r κ y ≤ B) (hx : ‖x-y‖ ≤ R*r) :
    pressure f r κ x ≤ (2:ℝ)^κ * B + factor κ K α*R^α := by
  have ha := mul_pos (zero_lt_one.trans_le hR) hr
  have h₁ := shift hm.density hk ha ha le_rfl (one_mul _).ge y x
  rw [norm_sub_rev y x] at h₁
  refine (hm.radius hk hα hr ha x).trans ?_
  rw [mul_div_cancel_right₀ _ hr.ne']
  refine add_le_add (h₁.trans ?_) le_rfl
  refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ hk.le)
    ((decreasing hm.density hk hr (le_mul_of_one_le_left hr.le hR) y).trans hy)
    (pressure_nn hm.density _ _ _) (by positivity)
  linarith only [(div_le_one ha).mpr hx]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
