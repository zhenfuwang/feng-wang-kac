import FengWangKac.SharpLowerPair
import FengWangKac.SharpLowerLikelihood

/-! # Comparing two-label observables with an integrable inverse-square majorant -/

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

theorem first_of_square (hi : Integrable F) (hp : ∀ᵐ V, 0 ≤ F V)
    (hm : Measurable X) (hs : Integrable (fun V => F V * X V^2)) :
    Integrable (fun V => F V * X V) := by
  refine (hi.add'' hs).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hp] with V hv
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv,← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ hv
  nlinarith only [sq_abs (X V),sq_nonneg (|X V| - 1)]

def SingularTest (C : ℝ) (K : Velocity × Velocity → ℝ) : Prop :=
  Measurable K ∧ ∀ v w, |K (v,w)| ≤ C * inverse v w

theorem SingularTest.square (h : SingularTest C K)
    (hp : ∀ᵐ V, 0 ≤ Y₂ V) (hi : Integrable Y₂)
    (hs : Integrable (fun V => Y₂ V * singular V ^ 2)) :
    Integrable (fun V => Y₂ V * two K V ^ 2) ∧
    (∫ V, Y₂ V * two K V ^ 2) ≤ C^2 * ∫ V, Y₂ V * singular V ^ 2 := by
  have he : ∀ᵐ V ∂volume, Y₂ V * two K V ^ 2 ≤ C^2 * (Y₂ V * singular V ^ 2) := by
    filter_upwards [hp] with V hv
    have hb := pow_le_pow_left₀ (abs_nonneg _) (h.2 (V 0) (V 1)) 2
    rw [sq_abs,mul_pow] at hb
    exact (mul_le_mul_of_nonneg_left hb hv).trans_eq (by unfold singular; ring)
  have hj : Integrable (fun V => Y₂ V * two K V ^ 2) := by
    refine (hs.const_mul (C^2)).mono' (hi.aestronglyMeasurable.mul
      ((two_meas h.1).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hp,he] with V hv hu
    rwa [Real.norm_of_nonneg (mul_nonneg hv (sq_nonneg _))]
  exact ⟨hj,(integral_mono_ae hj (hs.const_mul _) he).trans_eq (integral_const_mul _ _)⟩

theorem SingularTest.integrable (h : SingularTest C K)
    (hp : ∀ᵐ V, 0 ≤ Y₂ V) (hi : Integrable Y₂)
    (hs : Integrable (fun V => Y₂ V * singular V ^ 2)) :
    Integrable (fun V => Y₂ V * two K V) :=
  first_of_square hi hp (two_meas h.1) (h.square hp hi hs).1

theorem Majorant.comparison (h : Majorant l L Y₂)
    (hf : GaussianProfile l L f) (hc : Continuous f)
    (hx : Measurable Z₂) (hi : Integrable (fun V => Y₂ V * Z₂ V ^ 2)) :
    Integrable (fun V => tensorDensity f V * Z₂ V ^ 2) ∧
    (∫ V, tensorDensity f V * Z₂ V ^ 2) ≤ ∫ V, Y₂ V * Z₂ V ^ 2 := by
  have he := (h.bound hf hc).mono fun V hv => mul_le_mul_of_nonneg_right hv (sq_nonneg (Z₂ V))
  have hj : Integrable (fun V => tensorDensity f V * Z₂ V ^ 2) := by
    refine hi.mono' ((tensorDensity_integrable hf.integrable).aestronglyMeasurable.mul
      (hx.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [he] with V hv
    rwa [Real.norm_of_nonneg (mul_nonneg (tensorDensity_pos hf.pos V).le (sq_nonneg _))]
  exact ⟨hj,integral_mono_ae hj hi he⟩

def pairGap (hn : 2 ≤ n) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (K : Velocity × Velocity → ℝ) :=
  gap (marginalDensity hn F) (tensorDensity f) (two K)

theorem Bounds.comparison (h : Bounds l L D p M F f) (hn : 2 ≤ n)
    (hh : PairHardy F J) (hw : Majorant l L Y₂)
    (ha : 0 < a) (hk : SingularTest C K) :
    ((n:ℝ) * pairGap hn F f K)^2 ≤
      4*D * (a * (C^2 * J) + likelihoodCost a * (∫ V, Y₂ V * two K V ^ 2)) := by
  have hp := h.rate.pair (by decide : 0 < 2) hn
  obtain ⟨hi,hb⟩ := h.marginal_hardy hn hh
  obtain ⟨hj,hj'⟩ := hk.square hp.nonneg hp.integrable_left hi
  have he := (hk.square (ae_of_all _ fun V => (hw.positive V).le) hw.integrable hw.square).1
  obtain ⟨ht,ht'⟩ := hw.comparison h.profile h.cont (two_meas hk.1) he
  have hd := h.rate.entropy (by decide : 0 < 2) hn
  rw [Nat.cast_ofNat] at hd
  exact scaled_test hn hp ha (two_meas hk.1).aemeasurable hj ht hd
    (hj'.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) ht'

end FengWangKac.Sharp.Lower
