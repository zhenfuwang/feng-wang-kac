import FengWangKac.BoltzmannThermalTailLoss

/-! # A dyadic estimate for the cubic moment from excess mass -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem scalar (hy : 0 ≤ y) (hM : 0 < M) :
    min y (2*(2*M)) ^ 3 ≤ min y (2*M) ^ 3 + 64*M^2*max (y-M) 0 := by
  rcases le_total y (2*M) with h|h
  · rw [min_eq_left h,min_eq_left (show y ≤ 2*(2*M) by linarith only [h,hM])]
    exact le_add_of_nonneg_right (by positivity)
  have hl : 0 ≤ min y (2*M) := le_min hy (by positivity)
  refine le_trans (pow_le_pow_left₀ (le_min hy (by positivity)) (min_le_right y (2*(2*M))) 3)
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [show (2*(2*M))^3 = 64*M^2*M by ring]
  exact mul_le_mul_of_nonneg_left ((show M ≤ y-M by linarith only [h]).trans (le_max_left _ _))
    (by positivity)

def cube (P X : ℝ) := 4 + (64*X)/(1-(2:ℝ)^(3-P))

theorem ratio_lt (hp : 3 < P) : (2:ℝ)^(3-P) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hp)

theorem cubic_cut (hf : Density f) (hp : 3 < P) (hh : Decay f P X) (i : ℕ) :
    Expected volume (fun v => min (f v) (2*2^i) ^ 3)
      (cube P X - (64*X)/(1-(2:ℝ)^(3-P)) * (2^i:ℝ)^(3-P)) := by
  have hm := hf.measurable
  induction i with
  | zero =>
    rw [pow_zero,Real.one_rpow,mul_one,mul_one,cube,add_sub_cancel_right]
    have h₀ : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
    refine (h₀.scale (by norm_num : (0:ℝ) ≤ 4)).trans (mul_one _).le |>.mono
      (by fun_prop) (fun v => pow_nonneg (le_min (hf.nonneg v) (by norm_num)) _) ?_
    intro v
    rw [pow_succ]
    have hu : (min (f v) 2)^2 ≤ (4:ℝ) := by
      exact (pow_le_pow_left₀ (le_min (hf.nonneg v) zero_le_two)
        (min_le_right _ _) 2).trans (by norm_num)
    exact mul_le_mul hu (min_le_left _ _) (le_min (hf.nonneg _) zero_le_two) (by norm_num)
  | succ i ih =>
    let M := (2:ℝ)^i
    have hM : 0 < M := by unfold M; positivity
    have h₁ : Expected volume (Superlevel.excess M f) (X*M^(1-P)) :=
      ⟨excess_int hf hM.le,hh M hM⟩
    rw [pow_succ',Real.mul_rpow (by norm_num) hM.le]
    refine (ih.add (h₁.scale (by positivity : 0 ≤ 64*M^2))).trans ?_
      |>.mono (by fun_prop) (fun v => pow_nonneg (le_min (hf.nonneg _) (by positivity)) _)
        (fun v => scalar (hf.nonneg v) hM)
    have hn := (sub_pos.mpr (ratio_lt hp)).ne'
    rw [show (2^i:ℝ)^(3-P) = M^2*M^(1-P) by
      rw [show 3-P = 2+(1-P) by ring,Real.rpow_add hM,Real.rpow_two]]
    exact le_of_eq (by field_simp; ring)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
