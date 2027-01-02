import FengWangKac.BoltzmannLandingBackward

/-! # Comparing focused small caps with a single terminal mass envelope -/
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

theorem inner_mass (hf : Density f) (hR : 0 < R) (hw : guard f y R ≤ M) :
    mass f y R ≤ M := by
  have hh := guard_bound hf hR le_rfl y
  rw [div_self hR.ne',one_pow,one_mul] at hh
  exact hh.trans hw

theorem enlarged (hf : Density f) (hR : 0 < R) (hw : guard f y R ≤ M)
    (ha : 1 ≤ A) (hr : r + ‖x-y‖ ≤ A*R) :
    mass f x r ≤ A^4*M := by
  have h₁ : closedBall x r ⊆ closedBall y (A*R) := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      ((add_le_add hv le_rfl).trans hr)
  have h₂ := mass_guard hf hR (le_mul_of_one_le_left hR.le ha) y
  rw [mul_div_cancel_right₀ _ hR.ne'] at h₂
  exact (setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
    (Eventually.of_forall h₁)).trans (h₂.trans (mul_le_mul_of_nonneg_left hw (by positivity)))

theorem off_center (hf : Density f) (hr : 0 < r) (ha : 0 < a)
    (hu : r ≤ R/4) (hn : 2 ≤ n) (hw : guard f y R ≤ M) (hx : R/4 ≤ ‖x-y‖) :
    focused n a r y f x ≤ 16 * (4*a/R)^(2*n) * M := by
  have hR : 0 < R := by linarith
  have hd : 0 < ‖x-y‖ := by linarith
  have hM := (guard_nn hf hR y).trans hw
  have h₁ : 1 ≤ 4*‖x-y‖/R := (one_le_div hR).mpr (by linarith)
  have h₂ := (sample_ball hf hr x).trans (enlarged hf hR hw
    (by linarith : 1 ≤ 2*(4*‖x-y‖/R)) (by rw [mul_assoc,div_mul_cancel₀ _ hR.ne']; linarith))
  have h₃ : shade n a y x ≤ (a/‖x-y‖)^(2*n) := by
    rw [shade,pow_mul,div_pow a ‖x-y‖ 2]
    unfold square
    refine pow_le_pow_left₀ ?_ ?_ _
    · positivity
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg a))
  have h₄ := pow_le_pow_right₀ h₁ (show 4 ≤ 2*n by omega)
  refine (mul_le_mul h₃ h₂ (CapMass.cap_nonneg hf r x) (by positivity)).trans ?_
  rw [mul_pow (2:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2^4)) hM)
    (by positivity : 0 ≤ (a/‖x-y‖)^(2*n))).trans_eq ?_
  rw [show 4*a/R = a/‖x-y‖*(4*‖x-y‖/R) by field_simp,mul_pow]
  ring

theorem focused_bound (hf : Density f) (hr : 0 < r) (ha : 0 < a)
    (hu : r ≤ R/4) (hl : 4*a ≤ R) (hn : 2 ≤ n) (hw : guard f y R ≤ M)
    (x : Velocity) : focused n a r y f x ≤ 16*M := by
  have hR : 0 < R := by linarith
  have hM := (guard_nn hf hR y).trans hw
  rcases le_total ‖x-y‖ (R/4) with hx|hx
  · refine (mul_le_of_le_one_left (CapMass.cap_nonneg hf _ _) (shade_le ha n x y)).trans ?_
    have hh := enlarged hf hR hw (le_refl 1) (by linarith : r+‖x-y‖ ≤ 1*R)
    rw [one_pow,one_mul] at hh
    exact (sample_ball hf hr x).trans (hh.trans (by linarith))
  exact (off_center hf hr ha hu hn hw hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity)
      ((div_le_one hR).mpr hl))) hM)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
