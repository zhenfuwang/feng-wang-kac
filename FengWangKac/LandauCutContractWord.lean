import FengWangKac.LandauCutEnergyIdentity

/-! # Isolating all derivatives of the diffusion coefficients -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

variable {H : Entries}

def commutator (H : Entries) (I : Word) (f : Velocity → ℝ) (x : Velocity) :=
  ∑ i, ∑ j, Ordered.terms (H i j) (partialD [i,j] f) (splits I) x

theorem contract_smooth (ha : ∀ i j, ContDiff ℝ ∞ (H i j)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (contract H f) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => (ha i j).mul (smooth hf [i,j])

theorem contract_word (ha : ∀ i j, ContDiff ℝ ∞ (H i j)) (hf : ContDiff ℝ ∞ f)
    (I : Word) (x : Velocity) :
    partialD I (contract H f) x = contract H (partialD I f) x + commutator H I f x := by
  have hs (i j) : ContDiff ℝ ∞ (fun y => H i j y * partialD [i,j] f y) :=
    (ha i j).mul (smooth hf [i,j])
  rw [show contract H f = fun y => ∑ i, ∑ j, H i j y * partialD [i,j] f y from rfl,
    word_sum _ (F := fun i y => ∑ j, H i j y * partialD [i,j] f y)
      (fun i => ContDiff.sum fun j _ => hs i j)]
  unfold contract commutator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [word_sum _ (F := fun j y => H i j y * partialD [i,j] f y) (hs i),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Ordered.product (Ordered.jets_of_smooth _ (ha i j))
    (Ordered.jets_of_smooth _ (smooth hf [i,j])) (I := I) le_rfl]
  simp only [cons,nil,Walk.commute (smooth_D hf _) I,Walk.commute hf I]

theorem terms_bound (l : List Split) (hb : ∀ p ∈ l, |Ordered.pair f g p x| ≤ B) :
    |Ordered.terms f g l x| ≤ l.length * B := by
  induction l with
  | nil => simp [Ordered.terms]
  | cons p l ih =>
    have ht := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    change |Ordered.pair f g p x + Ordered.terms f g l x| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (hb p (by simp)) ht).trans_eq ?_)
    simp [add_mul,add_comm]

end Cut

end Landau

end FengWangKac
