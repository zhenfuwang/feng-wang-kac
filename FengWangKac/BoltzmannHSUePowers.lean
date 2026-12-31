import FengWangKac.BoltzmannHSUeHolder

/-! # Difference estimates with the optimal available power of the mesh -/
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

def order (d : ℕ) (α : ℝ) := (d:ℝ)+α

def rate (d : ℕ) (α : ℝ) (n : ℕ) := min (n:ℝ) (order d α)

def volumeFactor (k n : ℕ) := ((2:ℝ)^k+1)^n

theorem volumeFactor_pos (k n : ℕ) : 0 < volumeFactor k n := by
  unfold volumeFactor; positivity

theorem volumeFactor_mono (k : ℕ) (hi : i ≤ n) : volumeFactor k i ≤ volumeFactor k n :=
  pow_le_pow_right₀ (by simp) hi

theorem rate_step (d : ℕ) (α : ℝ) (n : ℕ) :
    rate (d+1) α (n+1) = 1 + rate d α n := by
  unfold rate order
  rw [add_min,Nat.cast_succ,Nat.cast_succ]
  congr 1 <;> ring

theorem rate_zero (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ) : rate 0 α (n+1) = α := by
  rw [rate,order,Nat.cast_zero,zero_add,min_eq_right]
  exact ha.2.trans (by simp)

theorem rate_high (ha : α ≤ 1) (hn : d < n) : rate d α n = order d α := by
  apply min_eq_right
  exact (add_le_add le_rfl ha).trans (by exact_mod_cast hn)

theorem rate_low (ha : 0 ≤ α) (hn : n ≤ d) : rate d α n = (n:ℝ) := by
  apply min_eq_left
  exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right ha)

theorem Holder.branch_bound (hf : Holder k α M d f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (hw : Fits xs h) (v : Velocity) :
    |branch xs f v| ≤ volumeFactor k xs.length * M * h^(rate d α xs.length) * tail k v := by
  have hM := hf.nonneg
  have h₀ := hh.1
  induction xs generalizing f d v with
  | nil =>
    rw [List.length_nil,rate_low ha.1 (Nat.zero_le _),Nat.cast_zero,Real.rpow_zero,mul_one,
      volumeFactor,pow_zero,one_mul]
    exact hf.size _
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := fits_cons.mp hw
    rw [List.length_cons,volumeFactor,pow_succ]
    cases d with
    | zero =>
      rw [rate_zero ha]
      cases xs with
      | nil =>
        refine (hf.2.2 hh hx v).trans ?_
        rw [List.length_nil,pow_zero,one_mul]
        have ht := tail_pos k v
        linarith only [show 0 ≤ (2:ℝ)^k * M*h^α*tail k v by positivity]
      | cons y ys =>
        have hi := ih hf hxs
        simp only [List.length_cons,rate_zero ha,volumeFactor] at hi ⊢
        refine (abs_sub _ _).trans ((add_le_add (hi (v+x)) (hi v)).trans ?_)
        have he := mul_le_mul_of_nonneg_left (tail_local k (hx.trans hh.2) v)
          (show 0 ≤ ((2:ℝ)^k+1)^(ys.length+1)*M*h^α by positivity)
        linarith only [he]
    | succ d =>
      obtain ⟨ξ,hξ,rfl⟩ := unit_step hh.1 hx
      obtain ⟨r,hr,he⟩ := branch_mean hf.c1 hh.1 ξ xs v
      rw [he,abs_mul,abs_of_pos hh.1,rate_step,Real.rpow_add hh.1,Real.rpow_one]
      have hi := ih (hf.next hξ) hxs (v+r • ξ)
      unfold volumeFactor at hi
      have hr' := (displacement hξ hr.1.le).trans (hr.2.le.trans hh.2)
      have ht := tail_pos k v
      refine (mul_le_mul_of_nonneg_left hi hh.1.le).trans ?_
      have hj := mul_le_mul_of_nonneg_left (tail_local k hr' v)
        (show 0 ≤ ((2:ℝ)^k+1)^xs.length*M*h^(rate d α xs.length)*h by positivity)
      linarith only [hj,show 0 ≤ ((2:ℝ)^k+1)^xs.length*M*h^(rate d α xs.length)*h*tail k v by positivity]

def budget (k d : ℕ) (M : ℝ) := volumeFactor k (d+2)*M

theorem budget_nonneg (k d : ℕ) (hM : 0 ≤ M) : 0 ≤ budget k d M :=
  mul_nonneg (volumeFactor_pos _ _).le hM

theorem Holder.length_bound (hf : Holder k α M j f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (hw : Fits xs h) (hn : xs.length ≤ d+2) (v : Velocity) :
    |branch xs f v| ≤ budget k d M * h^(rate j α xs.length) * tail k v := by
  have hp := hh.1
  have ht := tail_pos k v
  exact (hf.branch_bound ha hh hw v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (volumeFactor_mono k hn) hf.nonneg) (by positivity)) ht.le)

theorem Holder.uniform (hf : Holder k α M j f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (hw : Fits xs h) (hn : xs.length ≤ d+2) (v : Velocity) :
    |branch xs f v| ≤ budget k d M * h^(rate j α xs.length) := by
  have hi := hf.length_bound ha hh hw hn v
  have hp := hh.1
  have ht := budget_nonneg k d hf.nonneg
  exact hi.trans (mul_le_of_le_one_right (by positivity) (tail_one _ _))

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
