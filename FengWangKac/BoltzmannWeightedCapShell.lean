import FengWangKac.BoltzmannWeightedCapAngular

/-! # Restore the speed kernel and integrate over collision shells -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

def lossOn (v₀ : Velocity) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (S : Shell) :=
  ENNReal.ofReal ((S.2:ℝ)^γ) * circle b (sectionAt (scaled j₀ (discount j₀ v₀) f) S)

theorem lossOn_integral (v₀ : Velocity) (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    (∫⁻ S, lossOn j₀ v₀ b γ f S ∂shells) = ENNReal.ofReal ((discount j₀ v₀ * PowerWeight.Retained.diss j₀ b γ f)) := by
  unfold PowerWeight.Retained.diss
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((PowerWeight.Retained.cost_integrable j₀ hf hb hγ).const_mul (discount j₀ v₀))
    (ae_of_all _ (fun x => mul_nonneg (discount_pos _ _).le
      (PowerWeight.Retained.cost_nonneg j₀ hf.density x))),shell_integral b γ
        ((PowerWeight.Retained.measurable_cost j₀ hf).const_mul (discount j₀ v₀))]
  rfl


theorem restore_speed (v₀ : Velocity) (hγ : VerySoft γ) (hS : (S.2:ℝ) ≤ E) (b : Angular) (f : Velocity → ℝ) :
    circle b (sectionAt (scaled j₀ (discount j₀ v₀) f) S) ≤ ENNReal.ofReal (E^γ)⁻¹ * lossOn j₀ v₀ b γ f S := by
  have hp : 0 < (S.2:ℝ) := S.2.property
  have hE := hp.trans_le hS
  have hs := Real.rpow_le_rpow_of_nonpos hp hS (show γ ≤ 0 by linarith only [hγ.2])
  have hh : 1 ≤ (E^γ)⁻¹ * (S.2:ℝ)^γ := by
    rw [inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hs
  rw [lossOn,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have hh' : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((E^γ)⁻¹ * (S.2:ℝ)^γ) := by
    simpa using ENNReal.ofReal_le_ofReal hh
  exact (one_mul _).symm.trans_le (mul_le_mul_right' hh' _)

variable {j₀} in
theorem AtScale.shell (h : AtScale j₀ b δ ν₀ K) (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hr : 0 < r) (ht : 0 < t) (hs : s ≤ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (E : ℝ)
    (hR : (1+E)*δ ≤ 1) (S : Shell) :
    shellMass (inside f v₀ s r E) S ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀ * (E^γ)⁻¹) * lossOn j₀ v₀ b γ f S +
        shellMass (remainder f v₀ s t δ r E) S) := by
  by_cases hS : (S.2:ℝ) ∈ Icc r E
  · unfold shellMass
    simp_rw [inside_eq f v₀ s hS]
    apply (h hf hs ht S v₀ ((mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1:ℝ)) hS.2) hδ.1.le).trans hR)).trans
    apply mul_le_mul_left'
    apply add_le_add
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.1.le _),mul_assoc]
      exact mul_le_mul_left' (restore_speed j₀ v₀ hγ hS.2 _ _) _
    exact lintegral_mono fun e =>
      ENNReal.ofReal_le_ofReal (rest_bound hf.density ht hδ.1 hr hS v₀ e)
  rw [inside_zero f v₀ s hS]
  exact bot_le

variable {j₀} in
theorem AtScale.integrated (h : AtScale j₀ b δ ν₀ K) (hK : 0 ≤ K)
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hr : 0 < r) (ht : 0 < t) (hs : s ≤ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (hE : 0 < E)
    (hR : (1+E)*δ ≤ 1) :
    (∫ p, inside f v₀ s r E p) ≤ K *
      (δ^ν₀ * (E^γ)⁻¹ * (discount j₀ v₀ * PowerWeight.Retained.diss j₀ b γ f) + ∫ p, remainder f v₀ s t δ r E p) := by
  have hi := inside_meas hf v₀ s r E
  have ho := remainder_meas hf v₀ s t δ r E
  have hx := lintegral_mono (μ := shells) (h.shell hf hγ hr ht hs hδ v₀ E hR)
  rw [shellMass_integral hi (inside_int hf _ _ _ _) (inside_pos hf.density _ _ _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ (shellMass_meas ho),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lossOn_integral j₀ v₀ hf hb hγ,
    shellMass_integral ho (remainder_int hf _ _ _ _ _ _) (remainder_pos hf.density _ ht hδ.1 _ _)] at hx
  have h₁ : 0 ≤ ∫ p, remainder f v₀ s t δ r E p := integral_nonneg (remainder_pos hf.density _ ht hδ.1 _ _)
  have h₂ := mul_nonneg (discount_pos j₀ v₀).le (PowerWeight.Retained.diss_nonneg j₀ b γ hf.density)
  have h₃ : 0 ≤ δ^ν₀ * (E^γ)⁻¹ := mul_nonneg (Real.rpow_nonneg hδ.1.le _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (mul_nonneg h₃ h₂) h₁,ENNReal.ofReal_mul h₃]
  exact hx

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
