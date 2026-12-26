import FengWangKac.RotationSpectralPair

/-!
# The inverse angular Laplacian on a finite expansion

The multiplier 6/a kills the zero mode and is at most one on the
remaining spectrum. We apply it to the angular gradient of each
eigenfunction. This gives a test field whose norm is controlled by
the polynomial itself.
-/

noncomputable section
open Finset
open scoped ContDiff

namespace FengWangKac.Rotation.Spectral

structure Modes (s : Finset ℝ) (q : ℝ → Velocity → ℝ) : Prop where
  band : ∀ a ∈ s, a = 0 ∨ 6 ≤ a
  smooth : ∀ a ∈ s, ContDiff ℝ ∞ (q a)
  equation : ∀ a ∈ s, ∀ x, lap (q a) x = -a * q a x

def total (s : Finset ℝ) (q : ℝ → Velocity → ℝ) (x : Velocity) :=
  ∑ a ∈ s, q a x

def field (s : Finset ℝ) (q : ℝ → Velocity → ℝ) (i : Fin 3) (x : Velocity) :=
  ∑ a ∈ s, 6 / a * X i (q a) x

namespace Modes

variable {s : Finset ℝ} {q : ℝ → Velocity → ℝ} {ρ f : Velocity → ℝ}
variable (m : Modes s q)

include m

theorem continuous_total : Continuous (total s q) :=
  continuous_finset_sum _ fun a ha => (m.smooth a ha).continuous

theorem continuous_field (i : Fin 3) : Continuous (field s q i) :=
  continuous_finset_sum _ fun a ha =>
    continuous_const.mul (X_smooth i (m.smooth a ha)).continuous

theorem norm_total (h : Weight ρ) :
    pair ρ (total s q) (total s q) = ∑ a ∈ s, pair ρ (q a) (q a) := by
  have hs : ∀ a ∈ s, Continuous (q a) := fun a ha => (m.smooth a ha).continuous
  refine (pair_sum_one h m.continuous_total hs).trans (sum_congr rfl fun a ha => ?_)
  rw [pair_comm]
  refine (pair_sum_one h (hs a ha) hs).trans ?_
  rw [sum_eq_single_of_mem a ha]
  exact fun b hb hba => orthogonal h (m.smooth a ha) (m.smooth b hb)
    (m.equation a ha) (m.equation b hb) (Ne.symm hba)

theorem against_field (h : Weight ρ) (hf : ContDiff ℝ ∞ f) :
    (∑ i, pair ρ (X i f) (field s q i)) =
      ∑ a ∈ s, 6 / a * (a * pair ρ f (q a)) := by
  calc
    _ = ∑ i, ∑ a ∈ s, 6 / a * pair ρ (X i f) (X i (q a)) :=
      sum_congr rfl fun i _ => pair_sum (q := fun a => X i (q a)) h (X_smooth i hf).continuous
        (fun a ha => (X_smooth i (m.smooth a ha)).continuous) (fun a => 6 / a)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_sum,← eigen h hf (m.smooth a ha) (m.equation a ha)]
      rfl

theorem against_rotation (h : Weight ρ) (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    (∑ i, pair ρ (X i (X j f)) (field s q i)) = 6 * pair ρ (X j f) (total s q) := by
  rw [m.against_field h (X_smooth j hf)]
  have hs : ∀ a ∈ s, Continuous (q a) := fun a ha => (m.smooth a ha).continuous
  rw [show pair ρ (X j f) (total s q) = ∑ a ∈ s, pair ρ (X j f) (q a) from
    pair_sum_one h (X_smooth j hf).continuous hs,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases hz : a = 0
  · subst a
    simp [zero_mode h hf (m.smooth _ ha) (m.equation _ ha) j]
  · rw [← mul_assoc,div_mul_cancel₀ _ hz]

theorem against_mode (h : Weight ρ) {a : ℝ} (ha : a ∈ s) :
    (∑ i, pair ρ (X i (q a)) (field s q i)) =
      6 / a * (a * pair ρ (q a) (q a)) := by
  rw [m.against_field h (m.smooth a ha),sum_eq_single_of_mem a ha]
  intro b hb hba
  rw [orthogonal h (m.smooth a ha) (m.smooth b hb) (m.equation a ha) (m.equation b hb)
    (Ne.symm hba),mul_zero,mul_zero]

theorem norm_field (h : Weight ρ) :
    (∑ i, pair ρ (field s q i) (field s q i)) ≤ 6 * pair ρ (total s q) (total s q) := by
  calc
    _ = ∑ i, ∑ a ∈ s, 6 / a * pair ρ (X i (q a)) (field s q i) := by
      refine sum_congr rfl fun i _ => ?_
      refine (pair_sum (q := fun a => X i (q a)) h (m.continuous_field i)
        (fun a ha => (X_smooth i (m.smooth a ha)).continuous) (fun a => 6 / a)).trans ?_
      exact sum_congr rfl fun a _ => congrArg ((6 / a) * ·) (pair_comm _ _ _)
    _ ≤ _ := by
      rw [sum_comm,m.norm_total h,mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [← mul_sum,m.against_mode h ha]
      have hp := nonneg h (q a)
      rcases m.band a ha with rfl|hx
      · simp only [div_zero,zero_mul]
        positivity
      · have ha' : 0 < a := lt_of_lt_of_le (by norm_num) hx
        rw [← mul_assoc (6 / a) a,div_mul_cancel₀ _ ha'.ne']
        exact mul_le_of_le_one_left (by positivity) ((div_le_one ha').mpr hx)

end Modes
end FengWangKac.Rotation.Spectral
