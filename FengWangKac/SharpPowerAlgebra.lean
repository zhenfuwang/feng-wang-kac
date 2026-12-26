import FengWangKac.SharpPowerLocal
import FengWangKac.SharpPowerBalance
import FengWangKac.KacEntropyYoungWeight

/-!
# Decomposition of the power balance

The absolute particle score A is shifted by the reference score U.
Testing with the power produces the relative Fisher term and the
reference defect. The last flux contains only the gradient of the
cutoff. Its radial part cancels identically.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.PowerLocal

open KacEntropyYoung KacPairLimit

variable {N : ℕ} {G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N} {T s p : ℝ}
  {χ : Configuration N → ℝ}

theorem shifted_mixed (V A U : Configuration N) (p : ℝ) :
    mixed V (p • (A - U)) U = p * (mixed V U A - collisionForm V U) := by
  simp only [mixed, collisionForm, pairCost, Finset.filter_lt_eq_Ioi,
    ← sub_div, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,
    real_inner_smul_left,inner_sub_left,coulomb_symmetric,real_inner_comm]

theorem shifted_form (V A U : Configuration N) (p : ℝ) :
    collisionForm V (p • (A - U)) =
      p ^ 2 * (collisionForm V A - 2 * mixed V U A + collisionForm V U) := by
  have h := KacEntropyYoung.expand V A U 1 (-1)
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at h
  rw [ims_collisionForm_smul,h]
  ring

theorem cost_eq (hG : PowerReference G U w T) (hs : s ∈ Ioc 0 T)
    (hχ : ContDiff ℝ ∞ χ) (F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (p : ℝ) (V : Configuration N) (hf : 0 < F V) :
    cost (multiplier χ (G s) p) (p - 1) F A V =
      p * powerDensity F (G s) p V * (χ V * (p - 1) *
        (collisionForm V (A V) - mixed V (U s V) (A V)) +
        mixed V (fun i => particleGradient χ i V) (A V)) := by
  have hg := hG.pos s (Ioc_subset_Icc_self hs) V
  have hx : p * powerDensity F (G s) p V =
      (p * G s V ^ (1 - p)) * F V ^ (p - 1) * F V := by
    rw [powerDensity,div_rpow hf.le hg.le,rpow_sub hg _ _, rpow_one,
      rpow_sub_one hf.ne']
    field_simp
  rw [hx]
  simp only [cost,mixed,collisionForm,Finset.filter_lt_eq_Ioi,← sub_div,← add_div,
    ← mul_div_assoc,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair,cutoffField,multiplier_gradient hG hs hχ,multiplier_gradient hG hs hχ,
    ← smul_sub,add_sub_add_comm,← smul_sub,real_inner_smul_left,inner_add_left,
    real_inner_smul_left]
  unfold multiplier
  ring

def gradientFlux (χ : Configuration N → ℝ) (V A : Configuration N) :=
  mixed V (fun i => particleGradient χ i V) A

def production (χ F G : Configuration N → ℝ)
    (A U : Configuration N → Configuration N) (w : Configuration N → ℝ)
    (p v : ℝ) (V : Configuration N) :=
  χ V * powerRateDensity F G (A - U) U w p v V -
    p * powerDensity F G p V * gradientFlux χ V (A V)

theorem production_eq (hG : PowerReference G U w T) (hs : s ∈ Ioc 0 T)
    (hχ : ContDiff ℝ ∞ χ) (F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (hp : 0 < p) (v : ℝ) (V : Configuration N) (hf : 0 < F V) :
    -cost (multiplier χ (G s) p) (p - 1) F A V +
        source (χ V) (F V) (G s V) p v (w s V) =
      production χ F (G s) A (U s) (w s) p v V := by
  rw [cost_eq hG hs hχ F A p V hf,production,powerRateDensity,powerRate,powerDefect,
    Pi.sub_apply,shifted_form,shifted_mixed,source,moment,gradientFlux]
  have he : -(p⁻¹) * (p ^ 2 * (collisionForm V (A V) - 2 * mixed V (U s V) (A V) +
        collisionForm V (U s V))) =
      -p * (collisionForm V (A V) - 2 * mixed V (U s V) (A V) + collisionForm V (U s V)) := by
    field_simp
  rw [he]
  unfold powerDensity
  ring

theorem gradientFlux_energy {ψ : ℝ → ℝ} (hc : Differentiable ℝ ψ)
    (n : ℕ) (V A : Configuration N) :
    gradientFlux (localEntropyWeight ψ n) V A =
      ψ (energy V) * (2 * diagonalCutoff n V) * gradientFlux (diagonalCutoff n) V A := by
  have hd : Differentiable ℝ (diagonalCutoff (N := N) n) :=
    (diagonalCutoff_smooth n).differentiable (by simp)
  have hw := hc.comp ((contDiff_energy (N := N)).differentiable (by simp))
  have hs := hd.mul hd
  simp only [gradientFlux,mixed, ← mul_div_assoc,Finset.mul_sum,localEntropyWeight,sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [particleGradient_mul (hw V) (hs V),particleGradient_mul (hw V) (hs V),
    ims_particleGradient_square hd,ims_particleGradient_square hd,
    particleGradient_comp_energy hc,particleGradient_comp_energy hc,add_sub_add_comm,
    ← smul_sub,← smul_sub,← smul_sub,← smul_sub,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    coulomb_orthogonal,Function.comp_apply]
  ring

end FengWangKac.Sharp.PowerLocal
