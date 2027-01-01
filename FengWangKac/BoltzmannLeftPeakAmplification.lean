import FengWangKac.BoltzmannLeftPeakPotential
import FengWangKac.BoltzmannSuperlevelTrace
import FengWangKac.BoltzmannRightPeakClassical

/-! # Asymptotic absence of growth at every fixed Type I height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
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

/-- On a backward cone, any prescribed factor larger than one suffices.
No boundedness is assumed between the starting and terminal slices. -/
theorem amplification (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hT : 0 ≤ T) (hH : 0 < H) (hC : 0 < C) (hD : 1 < D₀) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ s ∈ Icc (0:ℝ) T, T-s ≤ H*r^A →
      (∀ᵐ v, u s v ≤ C/r) → ∀ t ∈ Icc s T, ∀ᵐ v, u t v ≤ D₀*C/r := by
  have hp := one_pos.trans hD
  have hβ := b.second_pos
  let ε := log D₀/(2*b.betaTwo*H+1)
  have hlog := Real.log_pos hD
  have hε : 0 < ε := by unfold ε; positivity
  have he : 2*b.betaTwo*(H*ε) < log D₀ := by
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right (lt_add_one _) hε).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  obtain ⟨r₀,hr₀,hh⟩ := loss hl hb P₂ hT hH (mul_pos hp hC) hε
  refine ⟨r₀,hr₀,fun r hr s hs hτ hu => ?_⟩
  have hr' := hr.1
  let Z := fun _ : ℝ => ε*r^(-A)
  have hz : CappedLoss.Majorant u γ (D₀*C/r) s T Z := by
    refine ⟨integrable_const _,ae_of_all _ (fun _ => by unfold Z; positivity),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hh r hr y ⟨hs.1.trans hy.1.le,hy.2⟩ ((sub_le_sub_left hy.1.le T).trans hτ)
  refine hz.propagate hl hs.1 hs.2 (by positivity) (by positivity) hu ?_
  rw [show D₀*C/r/(C/r) = D₀ by field_simp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  unfold Z
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs.2]
  refine (mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ ε*r^(-A))).trans_eq ?_
  rw [Real.rpow_neg hr'.le]
  field_simp

/-- At a singular terminal time every earlier slice in a fixed backward
cone exceeds the prescribed height, however large its coefficient is. -/
theorem exclusion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (hc : γ+ν₀ < -2) (hT : 0 < T)
    (h : ¬ LocallyBounded u T) (hH : 0 < H) (hC : 0 < C) :
    ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ s ∈ Icc (0:ℝ) T, T-s ≤ H*r^A →
      ¬ (∀ᵐ v, u s v ≤ C/r) := by
  obtain ⟨r₀,hr₀,hh⟩ := amplification hl hb P₂ hT.le hH hC (by norm_num : (1:ℝ) < 2)
  refine ⟨r₀,hr₀,fun r hr s hs hτ hu => h ((regular_height_iff hl hb hc.le hT).mpr ?_)⟩
  have hp := hr.1
  exact ⟨2*C/r,by positivity,hh r hr s hs hτ hu T ⟨hs.2,le_rfl⟩⟩

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
