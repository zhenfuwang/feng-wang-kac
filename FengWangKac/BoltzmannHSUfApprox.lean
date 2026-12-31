import FengWangKac.BoltzmannHSUeTemporal

/-! # Exact sampled derivative formulas for arbitrarily many mixed differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def mesh (xs : List Velocity) (p : ℝ) := xs.map (fun ξ => p • ξ)

theorem mesh_length (xs : List Velocity) (p : ℝ) : (mesh xs p).length = xs.length :=
  List.length_map _

theorem Holder.approx (hf : Holder k α M d f) (hw : Fits xs 1) (hn : xs.length = d)
    (hp : p ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    |branch (mesh xs p) f v - p^d*directions xs f v| ≤ p^d*(d*M*p^α) := by
  induction xs generalizing f v d with
  | nil => subst d; simp [mesh,branch,directions]
  | cons ξ ys ih =>
    obtain ⟨hξ,hy⟩ := fits_cons.mp hw
    rw [List.length_cons] at hn
    subst d
    have hh : mesh (ξ::ys) p = (p • ξ) :: mesh ys p := rfl
    obtain ⟨r,hr,he⟩ := branch_mean hf.c1 hp.1 ξ (mesh ys p) v
    have hM := hf.nonneg
    have hp₀ := hp.1
    have hi := ih (hf.next hξ) hy rfl (v+r • ξ)
    have ht := ((hf.next hξ).top hy rfl).2.2 hp
      ((displacement hξ hr.1.le).trans hr.2.le) v
    have hj := ht.trans (mul_le_of_le_one_right (by positivity) (tail_one _ _))
    rw [hh,he,directions,pow_succ',Nat.cast_add,Nat.cast_one]
    refine (abs_sub_le _ (p*p^ys.length*directions ys (along ξ f) (v+r • ξ)) _).trans ?_
    rw [mul_assoc p (p^ys.length),← mul_sub,← mul_assoc p (p^ys.length),← mul_sub,abs_mul,abs_of_pos hp₀,
      abs_mul,abs_of_pos (mul_pos hp₀ (pow_pos hp₀ _))]
    exact (add_le_add (mul_le_mul_of_nonneg_left hi hp₀.le)
      (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ p*p^ys.length))).trans_eq (by ring)

theorem branch_swap (ys zs : List Velocity) (f : Velocity → ℝ) :
    branch ys (branch zs f) = branch zs (branch ys f) := by
  induction ys with
  | nil => rfl
  | cons x ys ih => rw [branch,ih,branch,branch_inc]

theorem branch_append (ys zs : List Velocity) (f : Velocity → ℝ) :
    branch (ys ++ zs) f = branch ys (branch zs f) := by
  induction ys with
  | nil => rfl
  | cons x ys ih => rw [List.cons_append,branch,ih,branch]

theorem second_approx (hf : ∀ v, |f v - K*g v| ≤ M) (x y v : Velocity) :
    |inc x (inc y f) v - K*inc x (inc y g) v| ≤ 4*M := by
  have hi (w) := abs_le.mp (hf w)
  simp only [inc,abs_le]
  constructor <;> linarith only [hi v,hi (v+x),hi (v+y),hi (v+x+y)]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
