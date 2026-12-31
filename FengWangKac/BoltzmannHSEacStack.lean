import FengWangKac.BoltzmannHSEaaRiesz

/-! # Moving centers in a finite dyadic stack -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

def Stack (F : Velocity → ℝ → ℝ) (m : ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ s > (0:ℝ), ∀ ξ : ℕ → Velocity, (∀ i, ‖ξ i‖ ≤ m) →
    ∑ i ∈ Finset.range n, F (ξ i) (scale s i) ≤ K

theorem Stack.bound (n : ℕ) (h : ∀ x, ‖x‖ ≤ m → ∀ s > (0:ℝ), F x s ≤ K) :
    Stack F m n (n*K) := by
  intro s hs ξ hx
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    h (ξ i) (hx i) (scale s i) (scale_pos hs i)).trans_eq ?_
  simp [nsmul_eq_mul]

theorem Stack.absorb (hm : 0 ≤ m)
    (h₁ : ∃ K, Stack F m n K)
    (h₂ : ∀ K ≥ (0:ℝ), Stack F m n K → Stack F m n (P+K/2))
    (h₀ : ∀ x, ∀ r > (0:ℝ), 0 ≤ F x r) :
    Stack F m n (2*P) := by
  let A := {a : ℝ | ∃ s > (0:ℝ), ∃ ξ : ℕ → Velocity, (∀ i, ‖ξ i‖ ≤ m) ∧
    a = ∑ i ∈ Finset.range n, F (ξ i) (scale s i)}
  obtain ⟨K,hK⟩ := h₁
  have hb : BddAbove A := ⟨K,fun _ ⟨s,hs,ξ,hx,h⟩ => h.trans_le (hK s hs ξ hx)⟩
  have ht : Stack F m n (sSup A) :=
    fun s hs ξ hx => le_csSup hb ⟨s,hs,ξ,hx,rfl⟩
  let ξ₀ : ℕ → Velocity := fun _ => 0
  have hz (i : ℕ) : ‖ξ₀ i‖ ≤ m := (norm_zero (E := Velocity)).le.trans hm
  have hA : A.Nonempty := ⟨_,1,zero_lt_one,ξ₀,hz,rfl⟩
  have hp : 0 ≤ sSup A := le_trans
    (Finset.sum_nonneg fun i _ => h₀ _ _ (scale_pos zero_lt_one i))
    (ht 1 zero_lt_one ξ₀ hz)
  have hu : sSup A ≤ P+sSup A/2 := csSup_le hA
    (fun _ ⟨s,hs,ξ,hx,h⟩ => h.trans_le (h₂ _ hp ht s hs ξ hx))
  exact fun s hs ξ hx => (ht s hs ξ hx).trans (by linarith)

def series (g : Velocity → ℝ) (α : ℝ) (x : Velocity) (r : ℝ) := powerAt g x α r

theorem series_pos (hg : ∀ v, 0 ≤ g v) (α : ℝ) (x : Velocity) (r : ℝ) (hr : 0 < r) :
    0 ≤ series g α x r :=
  mul_nonneg (by positivity) (integral_nonneg hg)

def Radii (g : Velocity → ℝ) (m α J : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ m → ∀ s > (0:ℝ), (∫ v in closedBall x s, g v) ≤ J*s^α

theorem series_bound (h : Radii g m α J) (n : ℕ) :
    Stack (series g α) m n (n*J) := by
  apply Stack.bound
  intro x hx s hs
  unfold series powerAt
  rw [Real.rpow_neg hs.le,inv_mul_le_iff₀ (by positivity),mul_comm]
  exact h _ hx _ hs

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
