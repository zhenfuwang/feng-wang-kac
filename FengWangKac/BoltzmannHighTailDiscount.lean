import FengWangKac.BoltzmannHighTailVolume

/-! # Controlling the excess at each level with a Lorentz tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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

def unitCost (f : Velocity → ℝ) (θ M : ℝ) := M^(1-θ)*(tail M f)^θ

theorem unit_nn (hM : 0 < M) (f : Velocity → ℝ) (θ : ℝ) : 0 ≤ unitCost f θ M :=
  mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (tail_nn _ _) _)

theorem discounted (hf : Density f) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hh : L ≤ M) :
    L^(1-θ)*(tail M f)^θ ≤ M*(Superlevel.size M f)^θ + L^(1-θ)*(tail (2*M) f)^θ := by
  refine (mul_le_mul_of_nonneg_left (powered hf hM hθ)
    (show 0 ≤ L^(1-θ) by positivity)).trans ?_
  rw [mul_add,← mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (size_nn _ _) _)) _
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le hh
    (sub_nonneg.mpr hθ.2.le)) (show 0 ≤ M^θ by positivity)).trans_eq ?_
  rw [← Real.rpow_add hM,sub_add_cancel,Real.rpow_one]

theorem telescope (hf : Density f) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (n : ℕ) :
    unitCost f θ M ≤ (∑ i ∈ Finset.range n, (2^i*M)*(Superlevel.size (2^i*M) f)^θ) +
      M^(1-θ)*(tail (2^n*M) f)^θ := by
  induction n with
  | zero => simp [unitCost]
  | succ n ih =>
    have hh : M ≤ 2^n*M := le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num))
    rw [Finset.sum_range_succ,pow_succ',mul_assoc (2:ℝ) (2^n),add_assoc]
    exact ih.trans (add_le_add_left (discounted hf (hM.trans_le hh) hθ hM hh) _)

theorem Lorentz.unit (h : Lorentz f θ M X) (hf : Density f) (hM : 0 < M)
    (hθ : θ ∈ Ioo (0:ℝ) 1) : unitCost f θ M ≤ X := by
  have ht := (tail_tendsto hf hM).rpow_const (p := θ) (Or.inr hθ.1.le)
  have hl := (ht.const_mul (M^(1-θ))).const_add X
  rw [Real.zero_rpow hθ.1.ne',mul_zero,add_zero] at hl
  refine ge_of_tendsto' hl (fun n => ?_)
  exact (telescope hf hM hθ n).trans (add_le_add_right (h n) _)

theorem Lorentz.next (h : Lorentz f θ M X) (hM : 0 < M) : Lorentz f θ (2*M) X := by
  intro n
  have he := h (n+1)
  rw [Finset.sum_range_succ'] at he
  simp only [pow_succ,mul_assoc _ 2 M,pow_zero,one_mul] at he
  exact (le_add_of_nonneg_right (mul_nonneg hM.le
    (Real.rpow_nonneg (size_nn M f) θ))).trans he

theorem Lorentz.shift (h : Lorentz f θ M X) (hM : 0 < M) (n : ℕ) :
    Lorentz f θ (2^n*M) X := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.next (by positivity)

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
