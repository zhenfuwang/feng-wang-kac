import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity

/-!
# Velocity space, product densities and energy localization

We use the product of three-dimensional Lebesgue measures on particle configurations.
The particle count is a type index, so a marginal and a full law live on different spaces.
-/

noncomputable section

open MeasureTheory

namespace FengWangKac

abbrev Velocity := EuclideanSpace ℝ (Fin 3)
abbrev Configuration (N : ℕ) := Fin N → Velocity

variable {N : ℕ}

/-- Density of the tensorized one-particle reference measure. -/
def tensorDensity (f : Velocity → ℝ) (V : Configuration N) : ℝ :=
  ∏ i, f (V i)

theorem tensorDensity_nonneg {f : Velocity → ℝ} (hf : ∀ v, 0 ≤ f v)
    (V : Configuration N) : 0 ≤ tensorDensity f V :=
  Finset.prod_nonneg fun i _ => hf (V i)

theorem tensorDensity_pos {f : Velocity → ℝ} (hf : ∀ v, 0 < f v)
    (V : Configuration N) : 0 < tensorDensity f V :=
  Finset.prod_pos fun i _ => hf (V i)

theorem tensorDensity_permute (f : Velocity → ℝ) (V : Configuration N)
    (σ : Equiv.Perm (Fin N)) : tensorDensity f (V ∘ σ) = tensorDensity f V :=
  Equiv.prod_comp σ (fun i => f (V i))

theorem tensorDensity_integrable {f : Velocity → ℝ} (hf : Integrable f) :
    Integrable (tensorDensity (N := N) f) :=
  Integrable.fintype_prod (μ := fun _ : Fin N => volume) (f := fun _ => f) fun _ => hf

theorem integral_tensorDensity (f : Velocity → ℝ) :
    (∫ V : Configuration N, tensorDensity f V) = (∫ v, f v) ^ N := by
  simpa only [tensorDensity, Fintype.card_fin] using
    integral_fintype_prod_volume_eq_pow (ι := Fin N) f

theorem tensorDensity_mass_one {f : Velocity → ℝ} (hf : (∫ v, f v) = 1) :
    (∫ V : Configuration N, tensorDensity f V) = 1 := by
  rw [integral_tensorDensity, hf, one_pow]

/-- The Japanese bracket used in the paper. -/
def bracket (v : Velocity) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

theorem bracket_pos (v : Velocity) : 0 < bracket v := by
  unfold bracket
  positivity

@[simp] theorem bracket_sq (v : Velocity) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Definition 3.1 includes one unit of energy per particle. -/
def energy (V : Configuration N) : ℝ := ∑ i, bracket (V i) ^ 2

theorem energy_eq (V : Configuration N) : energy V = N + ∑ i, ‖V i‖ ^ 2 := by
  simp [energy, Finset.sum_add_distrib]

theorem energy_ge_count (V : Configuration N) : (N : ℝ) ≤ energy V := by
  rw [energy_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def lowEnergy (K : ℝ) (N : ℕ) : Set (Configuration N) := {V | energy V ≤ K * N}

def energyCutoff (ξ : ℝ → ℝ) (V : Configuration N) : ℝ := ξ (energy V / N)

theorem energyCutoff_eq_zero (hN : 0 < N) {K : ℝ} {ξ : ℝ → ℝ}
    (hξ : ∀ s, K ≤ s → ξ s = 0) {V : Configuration N} (hV : V ∉ lowEnergy K N) :
    energyCutoff ξ V = 0 := by
  apply hξ
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < N)).2 (le_of_not_ge hV)

end FengWangKac
