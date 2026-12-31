import FengWangKac.BoltzmannHSEtTrade

/-! # Control of the highest derivative at a fixed time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
theorem last (xs : List Velocity) (ξ : Velocity) (f : Velocity → ℝ) :
    directions (xs ++ [ξ]) f = along ξ (directions xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons y xs ih =>
    rw [List.cons_append,directions,directions]
    exact ih _

theorem last_fits : Fits (xs ++ [ξ]) 1 ↔ Fits xs 1 ∧ ‖ξ‖ ≤ 1 := by
  rw [Fits,Fits]
  simp [or_imp,forall_and]

def Highest (n : ℕ) (d Z : ℝ) (f : Velocity → ℝ) :=
  ∀ xs, Fits xs 1 → xs.length = n → Increments d Z (directions xs f)

structure Supply (n k : ℕ) (d M : ℝ) (f : Velocity → ℝ) : Prop where
  large : 1 ≤ M
  bound : ∀ w, |f w| ≤ M
  moment : Expected volume (Relaxation.weight (7*k) f) M
  below : ∀ xs, Fits xs 1 → xs.length < n →
    Mod d M (directions xs f) ∧ Size (7*k) M (directions xs f)

structure Family (n k : ℕ) (d R Z : ℝ) (f : Velocity → ℝ) : Prop where
  large : 1 ≤ R
  below : ∀ xs, Fits xs 1 → xs.length < n →
    Mod d R (directions xs f) ∧ Size k R (directions xs f)
  top : ∀ xs, Fits xs 1 → xs.length = n →
    (∀ v, |directions xs f v| ≤ R*Z^d) ∧
      Size k (R*Z) (directions xs f) ∧ Increments d Z (directions xs f)

def bundle (k : ℕ) (M : ℝ) :=
  max (M+1) (max (1 + 2^(7*k)*M/(π*4/3)) ((2^(7*k)+1)*M + 1))

theorem smaller_size (hf : Size k₀ M f) (hj : j ≤ k₀) (hm : M ≤ R) : Size j R f :=
  fun v => (hf v).trans (mul_le_mul hm (tail_anti hj v) (tail_pos _ _).le
    (((abs_nonneg _).trans (hf.bound 0)).trans hm))

theorem Supply.family (hs : Supply n k₀ d M f) (hf : Fast f) (hp : PositiveDensity f)
    (ht : Highest n d Z f) (hd : Margin d) (hz : 1 ≤ Z) :
    Family n k₀ d (bundle k₀ M) Z f := by
  have h₀ : M + 1 ≤ bundle k₀ M := le_max_left _ _
  have h₁ : M ≤ bundle k₀ M := by linarith
  have h₂ := zero_lt_one.trans_le hz
  refine ⟨hs.large.trans h₁,fun xs hw hn => ?_,fun xs hw hn => ?_⟩
  · obtain ⟨hm,hu⟩ := hs.below xs hw hn
    exact ⟨hm.change h₁,smaller_size hu (by omega) h₁⟩
  have hi := ht xs hw hn
  refine ⟨?_,?_,hi⟩
  · rcases List.eq_nil_or_concat xs with rfl|⟨ys,ξ,rfl⟩
    · exact fun v => (hs.bound v).trans (h₁.trans
        (le_mul_of_one_le_right (zero_le_one.trans (hs.large.trans h₁))
          (Real.one_le_rpow hz hd.pos.le)))
    rw [List.concat_eq_append,last] at hi ⊢
    rw [List.concat_eq_append,last_fits] at hw
    rw [List.length_concat] at hn
    have hp' := (hs.below ys hw.1 (by omega)).1
    exact fun v => (derivative_uniform (hf.dirs hw.1).c1 hp' hi hw.2 hd hz v).trans
      (mul_le_mul_of_nonneg_right h₀ (by positivity))
  rcases List.eq_nil_or_concat xs with rfl|⟨ys,ξ,rfl⟩
  · exact smaller_size (moment_size hp hs.moment hd hi hz) le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h₂.le)
  rw [List.concat_eq_append,last] at hi ⊢
  rw [List.concat_eq_append,last_fits] at hw
  rw [List.length_concat] at hn
  have hp' := (hs.below ys hw.1 (by omega)).2
  exact smaller_size (derivative_tail (hf.dirs hw.1).c1 hp' hi hw.2 hd hz) le_rfl
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h₂.le)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
