import FengWangKac.ItoFastSequence

/-! # Transferring rapid approximation to the stochastic integrals -/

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

variable [IsFiniteMeasure Q]

theorem Family.successive {p : ℕ → Pair Ω E} (h : Family Q ℱ S) (hp : ∀ n, p n ∈ S)
    (hu : FiniteEnergy Q u) (ht : 0 ≤ t) (n : ℕ) :
    (∫ x, ((p (n+1)).2 t x - (p n).2 t x)^2 ∂Q) ≤
    2 * ((∫ w, ‖(p (n+1)).1 w - u w‖^2 ∂window Q 0 t) +
      ∫ w, ‖(p n).1 w - u w‖^2 ∂window Q 0 t) := by
  have hi (m : ℕ) : Integrable (fun w => ‖(p m).1 w - u w‖^2) (window Q 0 t) :=
    ((h (hp m)).field.sub hu).integrable t ht
  have hj := (h (S.sub_mem (hp (n+1)) (hp n))).field.integrable t ht
  rw [h.dist_isometry (hp (n+1)) (hp n) ht,← integral_add (hi _) (hi _),← integral_const_mul]
  exact integral_mono hj (((hi (n+1)).add (hi n)).const_mul 2)
    (fun _ => square_triangle _ _ _)

theorem Family.converge {p : ℕ → Pair Ω E} (h : Family Q ℱ S) (hp : ∀ n, p n ∈ S)
    (hu : FiniteEnergy Q u) (he : Fast Q (fun n => (p n).1) u) (ht : 0 ≤ t) :
    ∀ᵐ x ∂Q, Tendsto (fun n => (p n).2 t x) atTop
      (𝓝 (limUnder atTop (fun n => (p n).2 t x))) := by
  obtain ⟨C,hC,hb⟩ := he
  refine fast_limit (f := fun n => (p n).2 t) (c := 4*C)
    (fun n => h.square_integrable (S.sub_mem (hp (n+1)) (hp n)) ht) ?_
  filter_upwards [hb t ht,(tendsto_add_atTop_nat 1).eventually (hb t ht)] with n hn hm
  refine (h.successive hp hu ht n).trans ?_
  have hv := hm.trans (mul_le_mul_of_nonneg_left (speed_next n) hC)
  linarith only [hn,hv]

end FengWangKac.Ito
