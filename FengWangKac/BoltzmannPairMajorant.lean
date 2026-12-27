import FengWangKac.BoltzmannKinetic
import FengWangKac.BoltzmannTensor

/-! # Integrability of the pair majorant against a product Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

theorem product_bell (C a : ℝ) (p : Pair) :
    product (bell C a) (bell C a) p =
      C^2 * exp (-(2*a)*‖center p‖^2) * exp (-(a/2)*speed p^2) := by
  have he : -a * ‖p.1‖^2 + -a * ‖p.2‖^2 =
      -(2*a)*‖center p‖^2 + -(a/2)*speed p^2 := by
    have hh := energy_eq p
    unfold energy at hh
    linarith only [congrArg (a * ·) hh]
  unfold product bell
  rw [mul_mul_mul_comm,← exp_add,he,exp_add,sq C]
  ring

theorem kinetic_product (hl : -3 ≤ γ) (hγ : γ ≤ 0) (ha : 0 < a) (C : ℝ) :
    Integrable (fun p => kinetic γ (speed p) * product (bell C a) (bell C a) p) := by
  have hi := ((gaussian_integrable_velocity (show 0 < 2*a by positivity)).const_mul
    (C^2)).mul_prod (kinetic_gaussian hl hγ (half_pos ha))
  rw [← Measure.volume_eq_prod] at hi
  apply (coordinates_preserving.integrable_comp_of_integrable hi).congr
  filter_upwards with p
  change C^2 * exp (-(2*a)*‖center p‖^2) *
    (kinetic γ (speed p) * exp (-(a/2)*speed p^2)) = _
  rw [product_bell,mul_left_comm]

theorem remaining_integrable (i j : Fin n) (hf : Integrable f) :
    Integrable (remaining (i := i) (j := j) f) :=
  Integrable.fintype_prod (μ := fun _ : {k : Fin n // ¬ (k = i ∨ k = j)} => volume)
    (f := fun _ => f) fun _ => hf

theorem integrable_pair_product (h : i ≠ j) (hf : Integrable f)
    {H : Pair → ℝ} (hi : Integrable (fun p => H p * product f f p)) :
    Integrable (fun V => H (extract i j V) * tensorDensity f V) := by
  have hh := hi.mul_prod (remaining_integrable i j hf)
  rw [← Measure.volume_eq_prod] at hh
  apply ((separate_preserving h).integrable_comp_of_integrable hh).congr
  filter_upwards with V
  simp only [Function.comp_apply,separate_fst,split_product h V,mul_assoc]

theorem kinetic_profile (hl : -3 ≤ γ) (hγ : γ ≤ 0) (ha : 0 < a)
    (C : ℝ) (h : i ≠ j) :
    Integrable (fun V => kinetic γ (speed (extract i j V)) * profile C a V) :=
  integrable_pair_product h ((gaussian_integrable_velocity ha).const_mul C)
    (H := fun p => kinetic γ (speed p)) (kinetic_product hl hγ ha C)

end FengWangKac.Boltzmann
