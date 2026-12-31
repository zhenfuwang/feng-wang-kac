import FengWangKac.BoltzmannHSEaaKernel

/-! # The cap estimate with only its own angular window charged -/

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

def AtScale (b : Angular) (δ ν₀ K : ℝ) : Prop :=
  ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
    ∀ ⦃s t : ℝ⦄, s ≤ δ → 0 < t → ∀ S : Shell, ∀ v₀ : Velocity,
    (∫⁻ e, ENNReal.ofReal (target f S v₀ s e) ∂surface) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀) * Fisher.circle b (sectionAt (Center.cost f) S) +
        ∫⁻ e, ENNReal.ofReal (rest f S v₀ s t δ e) ∂surface)

theorem angular (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ δ : ℝ, ∀ hd : δ ∈ Ioc (0:ℝ) (1/4),
      AtScale (windowLaw hb.folded hd.1) δ ν₀ K := by
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 8192) (angularConstant_pos (show 0 < l/6 by linarith [hb.lower_pos]) ν₀),?_⟩
  intro δ hd c C a A L f hf s t hs ht S v₀
  refine Two.rescale (show 0 < l/6 by linarith [hb.lower_pos]) hd.1 ν₀ ((area_lower (target_meas hf S v₀ s) hd).trans
    ((integrate_caps hf hd ht hs S v₀).trans ?_))
  exact mul_le_mul_left' (add_le_add
    (mul_le_mul_left' (average_upper hb (center_meas hf S) hd) _)
    (area_upper (rest_meas hf S v₀ s t δ) hd)) _

theorem AtScale.shell (h : AtScale b δ ν₀ K) (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hr : 0 < r) (ht : 0 < t) (hs : s ≤ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (E : ℝ) (S : Shell) :
    shellMass (inside f v₀ s r E) S ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀ * (E^γ)⁻¹) * lossOn b γ f S +
        shellMass (remainder f v₀ s t δ r E) S) := by
  by_cases hS : (S.2:ℝ) ∈ Icc r E
  · unfold shellMass
    simp_rw [inside_eq f v₀ s hS]
    apply (h hf hs ht S v₀).trans
    apply mul_le_mul_left'
    apply add_le_add
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.1.le _),mul_assoc]
      exact mul_le_mul_left' (restore_speed hγ hS.2 _ _) _
    exact lintegral_mono fun e =>
      ENNReal.ofReal_le_ofReal (rest_bound hf.density ht hδ.1 hr hS v₀ e)
  rw [inside_zero f v₀ s hS]
  exact bot_le

theorem AtScale.integrated (h : AtScale b δ ν₀ K) (hK : 0 ≤ K)
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hr : 0 < r) (ht : 0 < t) (hs : s ≤ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (hE : 0 < E) :
    (∫ p, inside f v₀ s r E p) ≤ K *
      (δ^ν₀ * (E^γ)⁻¹ * Center.diss b γ f + ∫ p, remainder f v₀ s t δ r E p) := by
  have hi := inside_meas hf v₀ s r E
  have ho := remainder_meas hf v₀ s t δ r E
  have hx := lintegral_mono (μ := shells) (h.shell hf hγ hr ht hs hδ v₀ E)
  rw [shellMass_integral hi (inside_int hf _ _ _ _) (inside_pos hf.density _ _ _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ (shellMass_meas ho),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lossOn_integral hf hb hγ,
    shellMass_integral ho (remainder_int hf _ _ _ _ _ _) (remainder_pos hf.density _ ht hδ.1 _ _)] at hx
  have h₁ : 0 ≤ ∫ p, remainder f v₀ s t δ r E p := integral_nonneg (remainder_pos hf.density _ ht hδ.1 _ _)
  have h₂ := Center.diss_nonneg b γ hf.density
  have h₃ : 0 ≤ δ^ν₀ * (E^γ)⁻¹ := mul_nonneg (Real.rpow_nonneg hδ.1.le _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (mul_nonneg h₃ h₂) h₁,ENNReal.ofReal_mul h₃]
  exact hx

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
