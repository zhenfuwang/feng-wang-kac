import FengWangKac.BoltzmannMaster

/-! # Duality for the finite-frequency particle generator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}

variable {Φ : Configuration n → ℝ}

theorem step_symmetric (hb : W.pair.Bounded L) (hf : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hc : ∀ V, ‖Φ V‖ ≤ C)
    (h : i ≠ j) :
    (∫ V, Φ V * step W i j F V) = ∫ V, F V * step W i j Φ V := by
  rw [step_eq W h,step_eq W h]
  exact (Rate.bounded_particle h hb).symmetric hf hm hc

theorem step_test_integrable (hb : W.pair.Bounded L) (hf : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hc : ∀ V, ‖Φ V‖ ≤ C)
    (h : i ≠ j) : Integrable (fun V => F V * step W i j Φ V) := by
  have he : Integrable (fun x => F x.1 * (W.particle h).move Φ x) (W.particle h).law := by
    simpa only [mul_comm] using (Rate.bounded_particle h hb).test_move hf hm hc
  have hi := ((W.particle h).law_integrable.mp he).integral_prod_left
  simp_rw [mul_left_comm ((W.particle h).rate _) (F _) _,integral_const_mul] at hi
  rw [step_eq W h]
  exact hi

theorem pairing_formula (W : Rate) (F Φ : Configuration n → ℝ)
    (hi : ∀ i j, i ≠ j → Integrable (fun V => Φ V * step W i j F V)) :
    (∫ V, Φ V * master W F V) = ((n:ℝ)-1)⁻¹ *
      pairs (fun i j => ∫ V, Φ V * step W i j F V) := by
  have he (V) : Φ V * master W F V =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => Φ V * step W i j F V) := by
    rw [master,mul_left_comm]
    simp only [pairs,Finset.mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [integral_const_mul,integral_pairs (H := fun i j V => Φ V * step W i j F V)
    (fun i j h => hi i j h.ne)]

theorem master_pairing (hb : W.pair.Bounded L) (hf : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hc : ∀ V, ‖Φ V‖ ≤ C) :
    (∫ V, Φ V * master W F V) = ((n:ℝ)-1)⁻¹ *
      pairs (fun i j => ∫ V, Φ V * step W i j F V) :=
  pairing_formula W F Φ (fun _ _ h => (step_integrable hb hf h).bdd_mul hm ⟨C,hc⟩)

theorem master_symmetric (hb : W.pair.Bounded L) (hf : Integrable F)
    (hm : AEStronglyMeasurable Φ volume) (hc : ∀ V, ‖Φ V‖ ≤ C) :
    (∫ V, Φ V * master W F V) = ∫ V, F V * master W Φ V := by
  rw [master_pairing hb hf hm hc,
    pairing_formula W Φ F (fun _ _ h => step_test_integrable hb hf hm hc h)]
  exact congrArg (_ * ·) (pairs_agree fun _ _ h => step_symmetric hb hf hm hc h.ne)

end FengWangKac.Boltzmann
