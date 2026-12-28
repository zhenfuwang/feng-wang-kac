import FengWangKac.ItoPredictable

/-! # Finite linear combinations of past-selected increments -/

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

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def elementary (ℱ : Filtration ℝ mΩ) (p : Pair Ω E) : Space Ω E :=
  Submodule.span ℝ {z | ∃ a, 0 ≤ a ∧ ∃ D, MeasurableSet[ℱ a] D ∧ cut a D p = z}

theorem elementary_cut (p : Pair Ω E) (ha : 0 ≤ a) (hd : MeasurableSet[ℱ a] D) :
    cut a D p ∈ elementary ℱ p :=
  Submodule.subset_span (show cut a D p ∈ {z | ∃ a, 0 ≤ a ∧
    ∃ D, MeasurableSet[ℱ a] D ∧ cut a D p = z} from ⟨a,ha,D,hd,rfl⟩)

theorem elementary_induction {P : Pair Ω E → Prop} (hq : q ∈ elementary ℱ p)
    (base : ∀ a, 0 ≤ a → ∀ D, MeasurableSet[ℱ a] D → P (cut a D p))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (c : ℝ) x, P x → P (c • x)) :
    P q := by
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,D,hd,rfl⟩ := hz
    exact base a ha D hd
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

end FengWangKac.Ito
