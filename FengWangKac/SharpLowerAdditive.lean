import FengWangKac.SharpLowerOffMean
import FengWangKac.SharpLowerExhaust

/-! # Additive observables with at most quadratic growth -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

def labelValue (F : Configuration n → ℝ) (φ : Velocity → ℝ) (i : Fin n) :=
  ∫ V, F V * φ (V i)

def mean (f φ : Velocity → ℝ) := ∫ v, φ v * f v

theorem product_value (hf : PositiveDensity f) (hm : Measurable φ) (i : Fin n) :
    labelValue (tensorDensity f) φ i = mean f φ :=
  (product_test hf (measurePreserving_eval (fun _ : Fin n => (hf.law : Measure Velocity)) i)
    hm).2.trans (hf.integral_law φ)

theorem label_common (he : ExchangeableDensity F) (φ : Velocity → ℝ) (i j : Fin n) :
    labelValue F φ i = labelValue F φ j := by
  simpa only [labelValue,Function.comp_apply,Equiv.swap_apply_left] using
    relabel_test he (Equiv.swap j i) (fun V => φ (V j))

theorem FiniteEnergy.label (h : FiniteEnergy F) (ha : Admissible φ) (i : Fin n) :
    Integrable (fun V => F V * φ (V i)) := by
  obtain ⟨B,hB,hb⟩ := ha.growth
  refine ((h.integrable.add'' h.energy).const_mul B).mono'
    (h.integrable.aestronglyMeasurable.mul
      (ha.smooth.continuous.comp (continuous_apply i)).aestronglyMeasurable) ?_
  filter_upwards [h.nonneg] with V hv
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv,mul_comm (F V),← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hb _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (label_energy V i)) hB)) hv

theorem FiniteEnergy.additive (h : FiniteEnergy F) (ha : Admissible φ)
    (he : ExchangeableDensity F) (i : Fin n) :
    Integrable (fun V => testSum φ V * F V) ∧
    (∫ V, testSum φ V * F V) = n * labelValue F φ i := by
  simp_rw [mul_comm (testSum φ _) (F _),testSum,Finset.mul_sum]
  refine ⟨integrable_finset_sum _ fun j _ => h.label ha j,?_⟩
  rw [integral_finset_sum _ (fun j _ => h.label ha j)]
  refine (Finset.sum_congr rfl (g := fun _ => labelValue F φ i)
    (fun j _ => label_common he φ j i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

theorem Bounds.generator (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hh : PairHardy F J) (hk : SingularTest C (weakKernel φ)) :
    Integrable (fun V => kacGenerator (testSum φ) V * F V) ∧
    (∫ V, |kacGenerator (testSum φ) V * F V|) ≤ ((n:ℝ)-1) * (1 + C^2 * J) ∧
    (∫ V, kacGenerator (testSum φ) V * F V) =
      ((n:ℝ)-1) * pairValue hn F (weakKernel φ) := by
  have he : (fun V => kacGenerator (testSum φ) V * F V) =ᵐ[volume]
      fun V => F V * offTest (weakKernel φ) V := by
    filter_upwards [generator_ae φ] with V hv
    rw [hv,mul_comm]
  obtain ⟨hi,hi'⟩ := h.off_mean hn hk.1 (h.pair_bound hn hh hk).1
  have hg := hi.congr he.symm
  refine ⟨hg,?_,(integral_congr_ae he).trans hi'⟩
  have ha : SingularTest C (fun z => |weakKernel φ z|) :=
    ⟨by simpa only [Real.norm_eq_abs] using hk.1.norm,
      fun v w => by rw [abs_abs]; exact hk.2 v w⟩
  obtain ⟨hj,hj'⟩ := h.pair_bound hn hh ha
  obtain ⟨hu,hu'⟩ := h.off_mean hn ha.1 hj
  refine (integral_mono_ae hg.abs hu ?_).trans (hu'.trans_le
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj') ?_))
  · filter_upwards [he,h.law.pair.nonneg] with V hv hp
    rw [hv,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (off_abs_le _ _) hp
  · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))

end FengWangKac.Sharp.Lower
