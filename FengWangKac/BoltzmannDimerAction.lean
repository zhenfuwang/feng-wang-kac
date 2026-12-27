import FengWangKac.BoltzmannDimerCoefficients

/-! # The positive symmetric integral operator of a pair weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

variable (D) (μ)

theorem act_nonneg (hf : ∀ z, 0 ≤ f z) (x : Velocity) : 0 ≤ D.act μ f x :=
  integral_nonneg fun _ => mul_nonneg (D.nonneg _) (hf _)

theorem act_scale (a : ℝ) (f : Velocity → ℝ) (x : Velocity) :
    D.act μ (fun z => a * f z) x = a * D.act μ f x := by
  simp_rw [act,mul_left_comm (D.kernel _) a,integral_const_mul]

variable [IsProbabilityMeasure μ]

theorem act_test (hf : Test f) : Test (D.act μ f) :=
  (D.kernel_test.mul (hf.comp measurable_snd)).int _

theorem row_test (x : Velocity) : Test (fun z => D.kernel (x,z)) :=
  D.kernel_test.comp (measurable_const.prodMk measurable_id)

theorem act_mono (hf : Test f) (hg : Test g) (h : ∀ z, f z ≤ g z) (x : Velocity) :
    D.act μ f x ≤ D.act μ g x :=
  integral_mono (((D.row_test x).mul hf).integ μ) (((D.row_test x).mul hg).integ μ)
    fun z => mul_le_mul_of_nonneg_left (h z) (D.nonneg _)

theorem act_add (hf : Test f) (hg : Test g) (x : Velocity) :
    D.act μ (fun z => f z + g z) x = D.act μ f x + D.act μ g x := by
  simp_rw [act,mul_add]
  exact integral_add (((D.row_test x).mul hf).integ μ) (((D.row_test x).mul hg).integ μ)

theorem act_sum {ι : Type*} {F : ι → Velocity → ℝ} (s : Finset ι)
    (hf : ∀ i, Test (F i)) (x : Velocity) :
    D.act μ (fun z => ∑ i ∈ s, F i z) x = ∑ i ∈ s, D.act μ (F i) x := by
  simp_rw [act,Finset.mul_sum]
  exact integral_finset_sum _ fun i _ => ((D.row_test x).mul (hf i)).integ μ

theorem act_symmetric (hf : Test f) (hg : Test g) :
    (∫ x, f x * D.act μ g x ∂μ) = ∫ z, D.act μ f z * g z ∂μ := by
  have h := (hf.comp (measurable_fst (β := Velocity))).mul
    (D.kernel_test.mul (hg.comp measurable_snd))
  simp_rw [act,← integral_const_mul,← integral_mul_const]
  rw [integral_integral_swap (h.integ _)]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with x
  rw [show D.kernel (x,z) = D.kernel (z,x) from D.symmetry (z,x)]
  ring

end Dimer

end Matching

end FengWangKac.Boltzmann
