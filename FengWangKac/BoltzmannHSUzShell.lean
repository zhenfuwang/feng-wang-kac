import FengWangKac.BoltzmannHSUzExpenses
import FengWangKac.BoltzmannFisherIntegratedGap

/-! # Integration over collision shells and transfer to the center dissipation -/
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

variable {H : Pair → ℝ}

def shellMass (H : Pair → ℝ) (S : Shell) :=
  ∫⁻ e, ENNReal.ofReal (H (atDirection S e)) ∂surface

theorem shellMass_meas (hm : Measurable H) : Measurable (shellMass H) :=
  (hm.ennreal_ofReal.comp shell_preserving.measurable).lintegral_prod_right'

theorem shellMass_integral (hm : Measurable H) (hi : Integrable H) (hp : ∀ p, 0 ≤ H p) :
    (∫⁻ S, shellMass H S ∂shells) = ENNReal.ofReal (∫ p, H p) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ← shell_preserving.lintegral_comp hm.ennreal_ofReal,
    lintegral_prod (fun p => ENNReal.ofReal (H (Function.uncurry atDirection p)))
      (hm.ennreal_ofReal.comp shell_preserving.measurable).aemeasurable]
  rfl

def lossOn (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (S : Shell) :=
  ENNReal.ofReal ((S.2:ℝ)^γ) * circle b (sectionAt (Center.cost f) S)

theorem lossOn_integral (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    (∫⁻ S, lossOn b γ f S ∂shells) = ENNReal.ofReal (Center.diss b γ f) := by
  rw [Center.diss,ofReal_integral_eq_lintegral_ofReal (Center.cost_integrable hf hb hγ)
    (ae_of_all _ (Center.cost_nonneg hf.density)),shell_integral b γ (Center.measurable_cost hf)]
  rfl

def CapBound (b : Angular) (ν₀ K : ℝ) : Prop :=
  ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
    ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ S : Shell, ∀ v₀ : Velocity,
    (∫⁻ e, ENNReal.ofReal (target f S v₀ δ e) ∂surface) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀) * circle b (sectionAt (Center.cost f) S) +
        ∫⁻ e, ENNReal.ofReal (rest f S v₀ δ e) ∂surface)

theorem inside_eq (f : Velocity → ℝ) (v₀ : Velocity) (δ : ℝ) (hS : (S.2:ℝ) ∈ Icc r E)
    (e : Direction) :
    inside f v₀ δ r E (atDirection S e) = target f S v₀ δ e := by
  have hs : speed (atDirection S e) ∈ Icc r E := by rw [speed_atDirection]; exact hS
  by_cases hv : (atDirection S e).1 ∈ closedBall v₀ δ
  · rw [inside,indicator_of_mem (show atDirection S e ∈ selector v₀ δ r E from ⟨hv,hs⟩),
      target,indicator_of_mem (show e ∈ {σ | (atDirection S σ).1 ∈ closedBall v₀ δ} from hv),
      incoming_atDirection]
    rfl
  rw [inside,indicator_of_notMem (show atDirection S e ∉ selector v₀ δ r E from fun h => hv h.1),
    target,indicator_of_notMem (show e ∉ {σ | (atDirection S σ).1 ∈ closedBall v₀ δ} from hv)]

theorem inside_zero (f : Velocity → ℝ) (v₀ : Velocity) (δ : ℝ) (hS : (S.2:ℝ) ∉ Icc r E) :
    shellMass (inside f v₀ δ r E) S = 0 := by
  simp only [shellMass,inside,indicator,selector,mem_setOf_eq,speed_atDirection,hS,and_false,
    if_false,ENNReal.ofReal_zero,lintegral_zero]

theorem restore_speed (hγ : VerySoft γ) (hS : (S.2:ℝ) ≤ E) (b : Angular) (f : Velocity → ℝ) :
    circle b (sectionAt (Center.cost f) S) ≤ ENNReal.ofReal (E^γ)⁻¹ * lossOn b γ f S := by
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

theorem CapBound.shell (h : CapBound b ν₀ K) (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hr : 0 < r) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (E : ℝ) (S : Shell) :
    shellMass (inside f v₀ δ r E) S ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀ * (E^γ)⁻¹) * lossOn b γ f S +
        shellMass (overhead f v₀ δ r E) S) := by
  by_cases hS : (S.2:ℝ) ∈ Icc r E
  · unfold shellMass
    simp_rw [inside_eq f v₀ δ hS]
    apply (h hf δ hδ S v₀).trans
    apply mul_le_mul_left'
    apply add_le_add
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.1.le _),mul_assoc]
      exact mul_le_mul_left' (restore_speed hγ hS.2 _ _) _
    exact lintegral_mono fun e =>
      ENNReal.ofReal_le_ofReal (rest_bound hf.density hδ.1 hr hS v₀ e)
  rw [inside_zero f v₀ δ hS]
  exact bot_le

theorem CapBound.integrated (h : CapBound b ν₀ K) (hK : 0 ≤ K)
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hr : 0 < r) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (hE : 0 < E) :
    (∫ p, inside f v₀ δ r E p) ≤ K *
      (δ^ν₀ * (E^γ)⁻¹ * Center.diss b γ f + ∫ p, overhead f v₀ δ r E p) := by
  have hi := inside_meas hf v₀ δ r E
  have ho := overhead_meas hf v₀ δ r E
  have hx := lintegral_mono (μ := shells) (h.shell hf hγ hr hδ v₀ E)
  rw [shellMass_integral hi (inside_int hf _ _ _ _) (inside_pos hf.density _ _ _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ (shellMass_meas ho),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lossOn_integral hf hb hγ,
    shellMass_integral ho (overhead_int hf _ _ _ _) (overhead_pos hf.density _ _ _ _)] at hx
  have h₁ : 0 ≤ ∫ p, overhead f v₀ δ r E p := integral_nonneg (overhead_pos hf.density _ _ _ _)
  have h₂ := Center.diss_nonneg b γ hf.density
  have h₃ : 0 ≤ δ^ν₀ * (E^γ)⁻¹ := mul_nonneg (Real.rpow_nonneg hδ.1.le _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (mul_nonneg h₃ h₂) h₁,ENNReal.ofReal_mul h₃]
  exact hx

end Fisher.LocalCap
end FengWangKac.Boltzmann
