import FengWangKac.ItoElementaryFamily

/-! # Local mean-square errors for elementary approximation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

def error (Q : Measure Ω) (T : ℝ) (u v : ℝ × Ω → E) : ℝ :=
  ∫ w, ‖u w - v w‖^2 ∂window Q 0 T

structure Approximable (Q : Measure Ω) (S : Space Ω E) (u : ℝ × Ω → E) : Prop where
  finite : FiniteEnergy Q u
  approx : Approx Q S u

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] [NormedSpace ℝ E] in
theorem error_eq_zero (he : u =ᵐ[window Q 0 T] v) : error Q T u v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [he] with w hw
  simp [hw]

theorem error_triangle {z : ℝ × Ω → E} (hu : FiniteEnergy Q u) (hv : FiniteEnergy Q v)
    (hz : FiniteEnergy Q z) (ht : 0 ≤ T) :
    error Q T u v ≤ 2 * (error Q T u z + error Q T v z) := by
  have hi : Integrable (fun w => ‖u w - z w‖^2) (window Q 0 T) :=
    (hu.sub hz).integrable T ht
  have hj : Integrable (fun w => ‖v w - z w‖^2) (window Q 0 T) :=
    (hv.sub hz).integrable T ht
  unfold error
  rw [← integral_add hi hj,← integral_const_mul]
  exact integral_mono ((hu.sub hv).integrable T ht) ((hi.add hj).const_mul 2)
    (fun _ => square_triangle _ _ _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
theorem error_add (Q : Measure Ω) (T : ℝ) (u v z : ℝ × Ω → E) :
    error Q T (u+z) (v+z) = error Q T u v := by
  simp only [error,Pi.add_apply,add_sub_add_right_eq_sub]

theorem error_smul (Q : Measure Ω) (T c : ℝ) (u v : ℝ × Ω → E) :
    error Q T (c • u) (c • v) = ‖c‖^2 * error Q T u v := by
  simp only [error,Pi.smul_apply,← smul_sub,norm_smul,mul_pow,integral_const_mul]

end FengWangKac.Ito
