import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # The minimum covering cost up to a moving endpoint -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

/-- An interval has center x, index i and radius twice the basic length R i. -/
def Covers (E : Set ℝ) (R : ℕ → ℝ) (F : Finset (ℕ × ℝ)) : Prop :=
  ∀ y ∈ E, ∃ z ∈ F, y ∈ Metric.ball z.2 (2 * R z.1)

def costs (E : Set ℝ) (R P : ℕ → ℝ) :=
  {a : ℝ | ∃ F : Finset (ℕ × ℝ), Covers E R F ∧ (∑ z ∈ F, P z.1) = a}

def prefixCost (E : Set ℝ) (R P : ℕ → ℝ) (t : ℝ) :=
  sInf (costs (E ∩ Iic t) R P)

structure Data (E : Set ℝ) (R P : ℕ → ℝ) : Prop where
  compact : IsCompact E
  length : ∀ i, 0 < R i
  price : ∀ i, 0 ≤ P i

theorem Data.nonempty (h : Data E R P) (t : ℝ) : (costs (E ∩ Iic t) R P).Nonempty := by
  classical
  let O (z : ℕ × ℝ) := Metric.ball z.2 (2 * R z.1)
  have hc : E ⊆ ⋃ z, O z := fun x _ =>
    mem_iUnion.mpr ⟨(0,x),mem_ball_self (mul_pos two_pos (h.length _))⟩
  obtain ⟨F,hF⟩ := h.compact.elim_finite_subcover O (fun _ => isOpen_ball) hc
  refine ⟨_,F,fun x hx => ?_,rfl⟩
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hF hx.1)
  exact ⟨z,hz,hx⟩

theorem Data.lower (h : Data E R P) (t : ℝ) : (0:ℝ) ∈ lowerBounds (costs (E ∩ Iic t) R P) := by
  rintro _ ⟨F,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => h.price _

theorem Data.nonneg (h : Data E R P) (t : ℝ) : 0 ≤ prefixCost E R P t :=
  le_csInf (h.nonempty t) (h.lower t)

theorem Data.le_cover (h : Data E R P) (hc : Covers (E ∩ Iic t) R F) :
    prefixCost E R P t ≤ ∑ z ∈ F, P z.1 :=
  csInf_le ⟨0,h.lower t⟩ ⟨F,hc,rfl⟩

theorem Data.mono (h : Data E R P) : Monotone (prefixCost E R P) := by
  intro s t hst
  apply le_csInf (h.nonempty t)
  rintro _ ⟨F,hF,rfl⟩
  exact h.le_cover fun y hy => hF y ⟨hy.1,le_trans hy.2 hst⟩

theorem Data.zero (h : Data E R P) (he : ∀ y ∈ E, t < y) : prefixCost E R P t = 0 := by
  have hc : Covers (E ∩ Iic t) R ∅ := fun y hy => ((he y hy.1).not_ge hy.2).elim
  exact le_antisymm (by simpa using h.le_cover hc) (h.nonneg t)

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
