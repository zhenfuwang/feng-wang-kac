import FengWangKac.BoltzmannHSUfSchwartz

/-! # Weighted finite differences of every order on positive time strips -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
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

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
def factor : List Velocity → ℝ
  | [] => 1
  | x::xs => ‖x‖ * factor xs

theorem factor_nonneg (xs : List Velocity) : 0 ≤ factor xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (norm_nonneg _) ih

/-- Control all differences through order d, including nonuniform steps. -/
def Shape (k d : ℕ) (M : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ ⦃xs⦄, Fits xs 1 → xs.length ≤ d →
    ∀ v, |branch xs f v| ≤ M*factor xs*tail k v

theorem Shape.size (h : Shape k d M f) : Size k M f := by
  intro v
  simpa only [factor,branch,mul_one] using h (fits_nil _) (Nat.zero_le d) v

theorem Shape.nonneg (h : Shape k d M f) : 0 ≤ M :=
  (abs_nonneg _).trans (h.size.bound 0)

theorem Shape.mono (h : Shape k d M f) (hk : j ≤ k) (hd : n ≤ d) (hm : M ≤ L) :
    Shape j n L f := by
  intro xs hw hn v
  exact (h hw (hn.trans hd) v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hm (factor_nonneg xs))
    (tail_anti hk _) (tail_pos _ _).le (mul_nonneg (h.nonneg.trans hm) (factor_nonneg xs)))

theorem Shape.step (h : Shape k (d+1) M f) (hx : ‖x‖ ≤ 1) :
    Shape k d (M*‖x‖) (inc x f) := by
  intro xs hw hn v
  rw [branch_inc]
  have hi := h (fits_cons.mpr ⟨hx,hw⟩) (Nat.succ_le_succ hn) v
  rw [branch,factor,← mul_assoc] at hi
  exact hi

theorem Shape.first (h : Shape k (d+1) M f) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    |inc x f v| ≤ M*‖x‖*tail k v := (h.step hx).size v

theorem Shape.shift (h : Shape k d M f) (hx : ‖x‖ ≤ 1) :
    Shape k d (M*2^k) (Decay.translate x f) := by
  intro xs hw hn v
  unfold Decay.translate
  rw [branch_shift]
  exact (h hw hn (v+x)).trans ((mul_le_mul_of_nonneg_left (tail_local _ hx _)
    (mul_nonneg h.nonneg (factor_nonneg xs))).trans_eq (by ring))

theorem of_step (hs : Size k M f)
    (hd : ∀ ⦃x⦄, ‖x‖ ≤ 1 → Shape k d (M*‖x‖) (inc x f)) : Shape k (d+1) M f := by
  intro xs hw hn v
  cases xs with
  | nil => rw [branch,factor,mul_one]; exact hs v
  | cons x xs =>
    obtain ⟨hx,hw⟩ := fits_cons.mp hw
    rw [branch,factor,← mul_assoc,← branch_inc]
    exact hd hx hw (Nat.le_of_succ_le_succ hn) v

theorem of_jet (h : Jet k d f M) : Shape k d (M*(2^k)^d) f := by
  induction d generalizing f M with
  | zero =>
    intro xs hw hn v
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [he,branch,factor,pow_zero,mul_one,mul_one,← Real.norm_eq_abs]
    exact h.value _
  | succ d ih =>
    apply of_step
    · intro v
      rw [← Real.norm_eq_abs]
      have he := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) (n := d+1)
      exact (h.mono (le_mul_of_one_le_right h.nonneg he)).value v
    intro x hx
    rw [show M*(2^k)^(d+1)*‖x‖ = M*2^k*‖x‖*(2^k)^d by rw [pow_succ]; ring]
    exact ih (h.difference hx)

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
