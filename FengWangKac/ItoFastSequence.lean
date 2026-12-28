import FengWangKac.ItoApproximation

/-! # A single fast approximating sequence for the entire half-line -/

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

theorem Approx.sequence [IsFiniteMeasure Q] (h : Approx Q S u)
    (hf : Family Q ℱ S) (hu : FiniteEnergy Q u) :
    ∃ p : ℕ → Pair Ω E, (∀ n, p n ∈ S) ∧ Fast Q (fun n => (p n).1) u := by
  choose p hp he using fun n : ℕ => h n (Nat.cast_nonneg _) _ (speed_pos n)
  refine ⟨p,hp,1,zero_le_one,?_⟩
  intro T ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn
  rw [one_mul]
  have hi := ((hf (hp n)).field.sub hu).integrable n (Nat.cast_nonneg _)
  exact (integral_mono_measure (window_mono Q le_rfl hn)
    (ae_of_all _ fun _ => sq_nonneg _) hi).trans (he n)

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
theorem Fast.affine {F : ℕ → ℝ × Ω → E} (h : Fast Q F u) (v : ℝ × Ω → E) (c : ℝ) :
    Fast Q (fun n => v + c • F n) (v + c • u) := by
  obtain ⟨B,hb,he⟩ := h
  refine ⟨‖c‖^2 * B,by positivity,fun T ht => ?_⟩
  filter_upwards [he T ht] with n hn
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_left_eq_sub,← smul_sub,norm_smul,mul_pow]
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

end FengWangKac.Ito
