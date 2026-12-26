import FengWangKac.KacRound
import FengWangKac.KacRoundConvolution

/-!
# Vanishing errors bounded by a varying approximate identity

A fixed pointwise majorant is unnecessary. The lower approximation
min(B F, B Fₙ − Eₙ) tends to B F and is dominated by B F. The total
mass of Fₙ is exactly the mass of F, hence the error integral vanishes.
-/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution

namespace FengWangKac.KacReciprocal

variable {N : ℕ} {F : Configuration N → ℝ} {B : ℝ}

def major (n : ℕ) (F : Configuration N → ℝ) (V : Configuration N) :=
  ∫ W, roundMajor n (V-W) * F W

private theorem major_convolution (n : ℕ) (F : Configuration N → ℝ) :
    major n F = F ⋆[lsmul ℝ ℝ,volume] roundMajor n := by
  funext V
  simp only [major,convolution_lsmul,smul_eq_mul,mul_comm]

theorem major_integrable (h : Integrable F) (n : ℕ) : Integrable (major n F) := by
  rw [major_convolution]
  exact h.integrable_convolution _ (roundMajor_integrable n)

theorem major_mass (h : Integrable F) (n : ℕ) : (∫ V, major n F V) = ∫ V, F V := by
  rw [major_convolution,integral_convolution _ h (roundMajor_integrable n),roundMajor_integral]
  exact mul_one _

theorem major_nonneg (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (n : ℕ) (V : Configuration N) :
    0 ≤ major n F V := by
  apply integral_nonneg_of_ae
  filter_upwards [hp] with W hW
  exact mul_nonneg (roundMajor_nonneg _ _) hW

theorem major_limit (h : Integrable F) :
    ∀ᵐ V ∂volume, Tendsto (fun n => major n F V) atTop (𝓝 (F V)) := by
  have ht : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) / 2)) atTop (𝓝 0) := by
    have h' := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 : ℝ)
    rw [zero_mul] at h'
    exact h'.congr (fun n => by field_simp)
  exact (KacRound.approximate (a := fun n => ((n : ℝ) + 1) / 2) (fun _ => by positivity)
    ht h.locallyIntegrable).mono fun _ hx => hx.1

theorem vanish {E : ℕ → Configuration N → ℝ}
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hB : 0 < B)
    (he : ∀ᶠ n in atTop, Integrable (E n) ∧ ∀ V, E n V ∈ Icc 0 (B * major n F V))
    (ht : ∀ᵐ V ∂volume, Tendsto (fun n => E n V) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ V, E n V) atTop (𝓝 0) := by
  let g n V := min (B * F V) (B * major n F V - E n V)
  have hlim : Tendsto (fun n => ∫ V, g n V) atTop (𝓝 (∫ V, B * F V)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun V => B * F V) ?_ ?_ (hi.const_mul _) ?_
    · filter_upwards [he] with n hn
      exact ((hi.const_mul B).inf (((major_integrable hi n).const_mul B).sub hn.1)).aestronglyMeasurable
    · filter_upwards [he] with n hn
      filter_upwards [hp] with V hV
      rw [Real.norm_of_nonneg (show 0 ≤ g n V from le_min (mul_nonneg hB.le hV)
        (sub_nonneg.mpr (hn.2 V).2))]
      exact min_le_left _ _
    · filter_upwards [ht,major_limit hi] with V hV hM
      have hh := (tendsto_const_nhds (x := B * F V)).min ((hM.const_mul B).sub hV)
      rw [sub_zero,min_self] at hh
      exact hh
  have hzero := (tendsto_const_nhds (x := ∫ V, B * F V)).sub hlim
  rw [sub_self] at hzero
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [he] with n hn
    exact integral_nonneg (fun V => (hn.2 V).1)
  · filter_upwards [he] with n hn
    have hM := (major_integrable hi n).const_mul B
    have hle := integral_mono ((hi.const_mul B).inf (hM.sub hn.1)) (hM.sub hn.1)
      (fun V => min_le_right _ _)
    change (∫ V, g n V) ≤ ∫ V, B * major n F V - E n V at hle
    rw [integral_sub hM hn.1,integral_const_mul,major_mass hi n] at hle
    rw [integral_const_mul]
    exact le_sub_comm.mp hle

end FengWangKac.KacReciprocal
