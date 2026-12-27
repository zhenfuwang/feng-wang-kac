import FengWangKac.BoltzmannGibbs
import FengWangKac.BoltzmannBoundedProduction

/-! # Finite kinetic energy from finite relative entropy -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}

def totalKinetic (V : Configuration n) := (momentumEnergy V).2

theorem measurable_totalKinetic : Measurable (totalKinetic (n := n)) :=
  contDiff_momentumEnergy.continuous.snd.measurable

theorem totalKinetic_nonneg (V : Configuration n) : 0 ≤ totalKinetic V :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg ‖V i‖

theorem single_kinetic (V : Configuration n) (i : Fin n) : ‖V i‖^2 ≤ totalKinetic V :=
  Finset.single_le_sum (f := fun j => ‖V j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem pair_kinetic (V : Configuration n) (i l : Fin n) :
    energy (extract i l V) ≤ 2 * totalKinetic V := by
  rw [two_mul]
  exact add_le_add (single_kinetic V i) (single_kinetic V l)

theorem entropic_of_pair {G : Configuration n → ℝ} (h : EntropyPair F G) :
    Entropic volume F G :=
  ⟨h.nonneg,h.pos.mono fun _ hz => hz.le,h.pos.mono fun _ hz _ => hz,
    h.mass,h.reference_mass,h.integrable⟩

theorem TwoGaussians.weighted (h : TwoGaussians f c C a A) (hf : PositiveDensity f) :
    Integrable (expWeight (tensorDensity (N := n) f) totalKinetic (a/2)) := by
  refine (profile_integrable (n := n) C (half_pos h.decay)).mono' ?_ ?_
  · exact ((tensorDensity_integrable hf.integrable).aemeasurable.mul
      (measurable_const.mul measurable_totalKinetic).exp.aemeasurable).aestronglyMeasurable
  filter_upwards with V
  have ht := tensorDensity_nonneg (fun v => (h.pos v).le) V
  have hb : tensorDensity f V ≤ profile C a V :=
    Finset.prod_le_prod (fun _ _ => (h.pos _).le) (fun _ _ => h.upper _)
  rw [expWeight,Real.norm_of_nonneg (mul_nonneg ht (exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq ?_
  rw [profile_eq,profile_eq,mul_assoc,← Real.exp_add,totalKinetic]
  congr 2
  ring

theorem TwoGaussians.kinetic_integrable (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f)) :
    Integrable (fun V => F V * totalKinetic V) :=
  ((entropic_of_pair hF).nonnegative_test (half_pos h.decay) (h.weighted hf)
    measurable_totalKinetic.aemeasurable (ae_of_all _ totalKinetic_nonneg)).1

end FengWangKac.Boltzmann
