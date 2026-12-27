import FengWangKac.BoltzmannDimerPaths

/-! # Comparison by open paths and one chain joining marked endpoints -/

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

variable (D) (μ) [IsProbabilityMeasure μ]

theorem seriesB_le (hN : 0 < N) (hs : 0 ≤ s) (m : ℕ) (x : Velocity) :
    D.seriesB μ s m x ≤ D.seriesA μ s m * D.path μ s m x := by
  induction m generalizing x with
  | zero => rw [D.seriesA_base μ,D.seriesB_base μ,D.path_init μ,one_mul]
  | succ m ih =>
    have h (z : Velocity) :
        D.seriesB μ s m z ≤ D.seriesA μ s (m+1) * D.path μ s m z :=
      (ih z).trans (mul_le_mul_of_nonneg_right (D.seriesA_step μ hs m)
        (D.path_nonneg μ hs m z))
    have ht := D.act_mono μ (D.seriesB_test μ s m)
      ((Test.const _).mul (D.path_test μ s m)) h x
    rw [D.seriesB_step μ hN,D.path_step μ]
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht hs)).trans_eq ?_
    rw [D.act_scale]
    ring

theorem advance (hN : 0 < N) (hs : 0 ≤ s) (m : ℕ) (x y : Velocity)
    {F G : Velocity → ℝ} (hf : Test F) (hg : Test G) (hp : ∀ z, 0 ≤ G z)
    (he : ∀ z, F z ≤ D.seriesA μ s m *
      (D.path μ s m z * D.path μ s m y + (N:ℝ)⁻¹ * G z))
    {c r : ℝ} (hr : c + s * D.act μ G x ≤ r) :
    D.single x * D.seriesB μ s (m+1) y + (N:ℝ)⁻¹ * c * D.seriesA μ s (m+1) +
      s * D.act μ F x ≤ D.seriesA μ s (m+1) *
      (D.path μ s (m+1) x * D.path μ s (m+1) y + (N:ℝ)⁻¹ * r) := by
  have hi : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have ha := (D.seriesA_pos μ hs (m+1)).le
  have hc (z : Velocity) : F z ≤ D.seriesA μ s (m+1) *
      (D.path μ s (m+1) y * D.path μ s m z + (N:ℝ)⁻¹ * G z) := by
    refine (he z).trans (mul_le_mul (D.seriesA_step μ hs m) ?_
      (add_nonneg (mul_nonneg (D.path_nonneg μ hs _ _) (D.path_nonneg μ hs _ _))
        (mul_nonneg hi (hp z))) ha)
    apply add_le_add_right
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (D.path_mono μ hs m y) (D.path_nonneg μ hs _ _)
  have ht := (Test.const (D.path μ s (m+1) y)).mul (D.path_test μ s m)
  have hk := (Test.const (N:ℝ)⁻¹).mul hg
  have hu := D.act_mono μ hf ((Test.const _).mul (ht.add hk)) hc x
  have hv := mul_le_mul_of_nonneg_left (D.seriesB_le μ hN hs (m+1) y) (D.positive x).le
  refine (add_le_add (add_le_add hv (le_refl _)) (mul_le_mul_of_nonneg_left hu hs)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr hi)) ha)
  rw [D.act_scale,D.act_add μ ht hk,D.act_scale,D.act_scale,D.path_step μ s m x]
  exact le_of_eq (by ring)

end Dimer

end Matching

end FengWangKac.Boltzmann
