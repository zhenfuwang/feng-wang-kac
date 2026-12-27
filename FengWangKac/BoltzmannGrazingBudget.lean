import FengWangKac.BoltzmannGrazingMass

/-! # Uniform integrability of the square of the tail-to-density bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums

def grazingCost (ν θ C : ℝ) := C * ∫ s in Ioc 0 (θ+1), s^(1-ν)

theorem grazingCost_nonneg (ν θ : ℝ) (hC : 0 ≤ C) : 0 ≤ grazingCost ν θ C := by
  refine mul_nonneg hC (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Real.rpow_nonneg hs.1.le _

theorem translated_grazing_power (hν : ν < 2) (hθ : 0 < θ) (hε : ε ∈ Ioc (0:ℝ) 1) :
    Expected (volume.restrict (Ioc 0 θ)) (fun s => (s+ε)^(1-ν))
      (∫ s in Ioc 0 (θ+1), s^(1-ν)) := by
  have hi : IntegrableOn (fun s : ℝ => s^(1-ν)) (Ioc 0 (θ+1)) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by positivity)).mpr (by linarith)
  have hm : Ioc (0+ε) (θ+ε) ⊆ Ioc 0 (θ+1) :=
    Ioc_subset_Ioc (by linarith [hε.1]) (by linarith [hε.2])
  have hu : ContinuousOn (fun s => (s+ε)^(1-ν)) (Icc 0 θ) := by
    intro s hs
    exact (show ContinuousAt (fun s => (s+ε)^(1-ν)) s by
      have := hs.1
      have := hε.1
      fun_prop (disch := linarith)).continuousWithinAt
  refine ⟨hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  have he : (∫ s in Ioc 0 θ, (s+ε)^(1-ν)) =
      ∫ s in Ioc (0+ε) (θ+ε), s^(1-ν) := by
    rw [← intervalIntegral.integral_of_le hθ.le,
      ← intervalIntegral.integral_of_le (show 0+ε ≤ θ+ε by linarith)]
    exact intervalIntegral.integral_comp_add_right (fun s => s^(1-ν)) ε
  exact he.trans_le (setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Real.rpow_nonneg hs.1.le _)
    (Eventually.of_forall hm))

theorem PowerAngles.square_density (h : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1) :
    Expected (volume.restrict (Ioc 0 θ)) (fun s => (s+ε)^2 * grazingDensity β ν θ ε s)
      (grazingCost ν θ C) := by
  refine ((translated_grazing_power h.exponent.2 h.angle.1 hε).scale h.upper_pos.le).mono_ae
    ((by fun_prop : Measurable (fun s : ℝ => (s+ε)^2)).mul (h.density_measurable ε)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (sq_nonneg _) (h.density_pos hε.1 hs).le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  refine (mul_le_mul_of_nonneg_left (h.density_bounds hε.1 hs).2 (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_two,← Real.rpow_add (add_pos hs.1 hε.1),
    show 2+(-1-ν) = 1-ν by ring]

def ratioCost (ν θ c C : ℝ) := (C / (ν*c))^2 * grazingCost ν θ C

theorem ratioCost_nonneg (ν θ c : ℝ) (hC : 0 ≤ C) : 0 ≤ ratioCost ν θ c C :=
  mul_nonneg (sq_nonneg _) (grazingCost_nonneg _ _ hC)

theorem PowerAngles.tail_square (h : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1) :
    Expected (volume.restrict (Ioc 0 θ))
      (fun s => (C / (ν*c) * (s+ε))^2 * grazingDensity β ν θ ε s) (ratioCost ν θ c C) := by
  simp only [mul_pow,mul_assoc]
  exact (h.square_density hε).scale (sq_nonneg _)

end FengWangKac.Boltzmann
