import FengWangKac.BoltzmannMasterTest
import FengWangKac.BoltzmannTensor

/-!
# The first equation of the hierarchy at a product density

Every bounded measurable test gives the Boltzmann bilinear operator
without a finite-particle correction. This fixes the time normalization.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

variable {k : Fin n}

theorem tagged_first (h : i ≠ j) (hb : W.pair.Bounded L)
    (hf : Integrable f) (h₁ : (∫ v, f v) = 1)
    (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) :
    (∫ V, φ (V i) * step W i j (tensorDensity f) V) = ∫ v, φ v * Q W f f v := by
  refine (step_pair_integral W h h₁ (fun p => φ p.1)).trans ?_
  have hi : Integrable (product f f) := hf.mul_prod hf
  have hs := (hb.generator hi).bdd_mul (hm.comp measurable_fst).aestronglyMeasurable
    ⟨C,fun p => hc p.1⟩
  refine (integral_prod _ hs).trans ?_
  simp only [Q,Function.comp_apply,integral_const_mul]

theorem tagged_other (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) (hb : W.pair.Bounded L)
    (hf : Integrable F) (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) :
    (∫ V, φ (V k) * step W i j F V) = 0 := by
  have hm' : AEStronglyMeasurable (fun V : Configuration n => φ (V k)) volume :=
    (hm.comp (measurable_pi_apply k)).aestronglyMeasurable
  rw [step_symmetric hb hf hm' (fun V => hc (V k)) h]
  simp [step,collide_unaffected _ _ hi hj]

theorem tagged_pair (h : i ≠ j) (hb : W.pair.Bounded L)
    (hf : Integrable f) (h₁ : (∫ v, f v) = 1)
    (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) (k : Fin n) :
    (∫ V, φ (V k) * step W i j (tensorDensity f) V) =
      (if i = k then (∫ v, φ v * Q W f f v) else 0) +
      (if j = k then (∫ v, φ v * Q W f f v) else 0) := by
  by_cases hi : i = k
  · subst k
    rw [tagged_first h hb hf h₁ hm hc,if_pos rfl,if_neg h.symm,add_zero]
  by_cases hj : j = k
  · subst k
    simp_rw [step_swap W j i]
    rw [tagged_first h.symm hb hf h₁ hm hc,if_neg h,if_true,zero_add]
  rw [tagged_other h (Ne.symm hi) (Ne.symm hj) hb (tensorDensity_integrable hf) hm hc,
    if_neg hi,if_neg hj,add_zero]

theorem first_hierarchy (hn : 2 ≤ n) (k : Fin n) (hb : W.pair.Bounded L)
    (hf : Integrable f) (h₁ : (∫ v, f v) = 1)
    (hm : Measurable φ) (hc : ∀ v, ‖φ v‖ ≤ C) :
    (∫ V, φ (V k) * master W (tensorDensity f) V) = ∫ v, φ v * Q W f f v := by
  have hN : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have hm' : AEStronglyMeasurable (fun V : Configuration n => φ (V k)) volume :=
    (hm.comp (measurable_pi_apply k)).aestronglyMeasurable
  rw [master_pairing hb (tensorDensity_integrable hf) hm' (fun V => hc (V k)),
    pairs_agree (fun _ _ h => tagged_pair h.ne hb hf h₁ hm hc k),pairs_marked,
    inv_mul_cancel_left₀ hN.ne']

end FengWangKac.Boltzmann
