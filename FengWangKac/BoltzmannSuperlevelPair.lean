import FengWangKac.BoltzmannSuperlevelPotential

/-! # A linear bound for the incoming mass above a density level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def tail (M : ℝ) (f : Velocity → ℝ) := ∫ v, excess M f v

def size (M : ℝ) (f : Velocity → ℝ) := ∫ v, gate M f v

theorem size_nn (M : ℝ) (f : Velocity → ℝ) : 0 ≤ size M f :=
  integral_nonneg fun v => (gate_mem M f v).1

theorem tail_nn (M : ℝ) (f : Velocity → ℝ) : 0 ≤ tail M f :=
  integral_nonneg (excess_nn M f)

theorem gate_low (hf : Density f) (M : ℝ) (v : Velocity) : M * gate M f v ≤ f v := by
  unfold gate
  split
  · next h => rw [mul_one]; exact h.le
  rw [mul_zero]
  exact hf.nonneg v

theorem excess_id (f : Velocity → ℝ) (M : ℝ) (v : Velocity) :
    min (f v) M + excess M f v = f v := by
  unfold excess
  rcases le_total (f v) M with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),add_zero]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem incoming_bound (hf : Density f) (hi : InverseBound f I) (hγ : VerySoft γ)
    (hM : 0 < M) :
    Expected volume (weightedPair γ (gate M f) f)
      (M⁻¹ * (coefficient γ I M * (M*size M f + tail M f))) := by
  have hm := hf.measurable
  have hg := gate_meas hm M
  have hu := gate_int hf hM
  have he := excess_int hf hM.le
  have h₁ := (pair_bound hf hi hγ hM (hm.min measurable_const)
    (fun v => le_min (hf.nonneg _) hM.le) (fun _ => min_le_left _ _)
    (fun _ => min_le_right _ _) hg (fun _ => (gate_mem _ _ _).1) hu).scale hM.le
  have h₂ := Fisher.Temporal.reverse (pair_bound hf hi hγ hM (measurable_const.mul hg)
    (fun v => mul_nonneg hM.le (gate_mem M f v).1) (gate_low hf M)
    (fun v => mul_le_of_le_one_right hM.le (gate_mem _ _ _).2)
    (show Measurable (excess M f) by unfold excess; fun_prop) (excess_nn M f) he)
  refine (((h₁.add h₂).scale (inv_pos.mpr hM).le).mono (by fun_prop)
    (fun p => mul_nonneg (gate_mem _ _ _).1
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _))) ?_).trans ?_
  · rintro ⟨v,w⟩
    simp only [weightedPair,Prod.swap_prod_mk,norm_sub_rev v w]
    apply le_of_eq
    field_simp
    linear_combination gate M f v * ‖w-v‖^γ * (excess_id f M w).symm
  unfold size tail
  exact le_of_eq (by ring)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
