import FengWangKac.BoltzmannWindowMassForward

/-! # Restricting the critical mass test to slowly growing velocity regions -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

open LocalMass

theorem moment_ball (hf : Density f) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : Expected volume (Relaxation.weight n f) B) (x : Velocity) :
    (bracket x)^n * (∫ y in closedBall x r, f y) ≤ 2^n*B := by
  have hi := hm.scale (by positivity : 0 ≤ (2:ℝ)^n)
  rw [← integral_const_mul]
  refine le_trans (setIntegral_mono_on (hf.integrable.integrableOn.const_mul _)
    hi.integrable.integrableOn measurableSet_closedBall (fun y hy => ?_))
    ((setIntegral_le_integral hi.integrable (ae_of_all _ (fun y =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (bracket_pos y).le n) (hf.nonneg y))))).trans hi.le)
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hy
  have hx : bracket x ≤ 2*bracket y := by
    linarith only [bracket_le_dist_add x y,bracket_ge_one y,hy,hr.2]
  rw [Relaxation.weight,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos x).le hx _) (hf.nonneg y)

theorem remote (hl : S.Limit φ u) (hj : 0 < j) (hz : 0 < z) (hδ : 0 < δ) (κ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ≥ (0:ℝ), ∀ x : Velocity, r^(-z) ≤ bracket x →
      (bracket x ^ j)^3 * (∫ y in closedBall x r, u t y) ≤ δ * r^κ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (κ/z))
  have h₁ := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨n,hn⟩ := exists_nat_gt (j*3)
  have h₂ : 0 < (n:ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast h₂
  obtain ⟨M,hM,hh⟩ := hl.moment (k+n) (by omega)
  filter_upwards [Ioc_mem_nhdsGT one_pos,
    small_cost (sub_pos.mpr h₁) hδ (2^(k+n)*M)] with r hr hp
  intro t ht x hx
  have hd := hl.density _ ht
  have hv := bracket_pos x
  have hr' := hr.1
  have ha : (bracket x ^ j)^3 ≤ bracket x ^ n := by
    rw [← Real.rpow_mul_natCast hv.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one x) (by push_cast; exact hn.le)
  have hb' := moment_ball hd hr (hh _ ht) x
  rw [pow_add,mul_assoc] at hb'
  have hm : 0 ≤ ∫ y in closedBall x r, u t y := integral_nonneg hd.nonneg
  have h₃ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx k) (mul_nonneg (pow_nonneg hv.le n) hm)).trans hb'
  rw [← Real.rpow_mul_natCast hr'.le,neg_mul,mul_comm z,Real.rpow_neg hr'.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr' _)] at h₃
  refine (mul_le_mul_of_nonneg_right ha hm).trans (h₃.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr'.le κ))))
  rw [mul_assoc,← Real.rpow_add hr',sub_add_cancel,mul_comm]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
