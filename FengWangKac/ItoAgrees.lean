import FengWangKac.ItoPredictableState

/-! # Agreement of stochastic representations up to fixed-time modifications -/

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

def Agrees (Q : Measure Ω) (p q : Pair Ω E) : Prop :=
  p.1 = q.1 ∧ ∀ t, 0 ≤ t → p.2 t =ᵐ[Q] q.2 t

omit [BorelSpace E] [SecondCountableTopology E]

namespace Agrees

omit [MeasurableSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem refl (Q : Measure Ω) (p : Pair Ω E) : Agrees Q p p :=
  ⟨rfl,fun _ _ => EventuallyEq.rfl⟩

omit [MeasurableSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem trans {z : Pair Ω E} (h : Agrees Q p q) (g : Agrees Q q z) : Agrees Q p z :=
  ⟨h.1.trans g.1,fun _ ht => (h.2 _ ht).trans (g.2 _ ht)⟩

omit [MeasurableSpace E] in
theorem linear {p' q' : Pair Ω E} (h : Agrees Q p p') (g : Agrees Q q q') (c : ℝ) :
    Agrees Q (p + c • q) (p' + c • q') := by
  refine ⟨by simp only [Prod.fst_add,Prod.smul_fst,h.1,g.1],fun t ht => ?_⟩
  filter_upwards [h.2 t ht,g.2 t ht] with x hx hy
  change p.2 t x + c * q.2 t x = p'.2 t x + c * q'.2 t x
  rw [hx,hy]

omit [NormedSpace ℝ E] in
theorem sound [IsFiniteMeasure Q] (h : Agrees Q p q) (hp : Sound Q ℱ p) (hq : Process ℱ q.2) :
    Sound Q ℱ q :=
  hp.modify (h.1 ▸ hp.field) hq h.2 (fun _ _ => EventuallyEq.of_eq h.1)

end Agrees

end FengWangKac.Ito
