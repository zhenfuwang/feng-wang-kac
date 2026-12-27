import FengWangKac.BoltzmannHardFrequency

/-! # The full-sphere hard-sphere kernel and its exact angular moments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


def coordinateAxis (i : Fin 3) : Direction := ⟨EuclideanSpace.single i 1,by simp⟩

theorem dot_square_sum (σ : Direction) :
    ∑ i, dot (coordinateAxis i) σ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (σ : Velocity)
  simpa [dot,coordinateAxis,EuclideanSpace.inner_single_left] using h.symm

theorem dot_square_int (e : Direction) :
    Integrable (fun σ => dot e σ ^ 2) surface := by
  refine (integrable_const (μ := surface) (1:ℝ)).mono'
    ((measurable_dot e).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_dot e σ) 2

theorem dot_square_integral (e : Direction) :
    (∫ σ, dot e σ ^ 2 ∂surface) = 4*π/3 := by
  have h := integral_finset_sum (f := fun i σ => dot (coordinateAxis i) σ ^ 2) (μ := surface) Finset.univ
    (fun i _ => dot_square_int (coordinateAxis i))
  have he (i : Fin 3) : (∫ σ, dot (coordinateAxis i) σ ^ 2 ∂surface) =
      ∫ σ, dot e σ ^ 2 ∂surface := angular_integral (· ^ 2) _ _
  simp only [dot_square_sum,he,integral_const,surface_mass,smul_eq_mul,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem uniform_second :
    (∫ σ, secondWeight (fun _ => (4*π)⁻¹) (dot pole σ) ∂surface) = 2/3 := by
  simp only [secondWeight]
  rw [integral_mul_const,integral_sub (integrable_const _) (dot_square_int pole),
    integral_const,surface_mass,smul_eq_mul,mul_one,dot_square_integral]
  field_simp
  ring

def hardSphere : Angular where
  value _ := (4*π)⁻¹
  measurable := measurable_const
  nonneg _ := by positivity
  positive := uniform_second.symm ▸ (by norm_num : (0:ℝ) < 2/3)

theorem hardSphere_cutoff : hardSphere.Cutoff := integrable_const _

@[simp] theorem hardSphere_mass : hardSphere.mass = 1 := by
  change (∫ _ : Direction, (4*π)⁻¹ ∂surface) = 1
  rw [integral_const,surface_mass,smul_eq_mul,mul_inv_cancel₀ (by positivity)]

@[simp] theorem hardSphere_beta : hardSphere.betaTwo = 2/3 := uniform_second

theorem hardSphere_rate (p : Pair) (σ : Direction) :
    full hardSphere 1 (p,σ) = speed p / (4*π) := by
  rw [hard_eq hardSphere zero_lt_one,Real.rpow_one,div_eq_mul_inv]
  rfl

end FengWangKac.Boltzmann
