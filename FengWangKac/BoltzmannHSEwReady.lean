import FengWangKac.BoltzmannHSEvBarrier

/-! # A common class for all lower spatial derivatives -/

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
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
def Ready (n k : ℕ) (d M : ℝ) (f : Velocity → ℝ) :=
  ∀ xs, Fits xs 1 → xs.length < n →
    Mod d M (directions xs f) ∧ Size k M (directions xs f)

theorem Ready.mono (hr : Ready n k₀ d M f) (hm : M ≤ R) (hk : j ≤ k₀) :
    Ready n j d R f := by
  intro xs hw hn
  obtain ⟨hi,hu⟩ := hr xs hw hn
  exact ⟨hi.change hm,smaller_size hu hk hm⟩

theorem Ready.lower (hr : Ready (n+1) k₀ d M f) (hx : ‖ξ‖ ≤ 1) :
    Ready n k₀ d M (along ξ f) := by
  intro xs hw hn
  exact hr (ξ::xs) (fits_cons.mpr ⟨hx,hw⟩) (Nat.succ_lt_succ hn)

theorem Ready.holder (hr : Ready (n+1) k₀ d M f) (hf : Fast f) :
    Holder k₀ 0 ((2^k₀+1)*M) n f := by
  induction n generalizing f with
  | zero =>
    have h₀ : Size k₀ M f := (hr [] (fits_nil _) (by simp)).2
    have hm := (abs_nonneg _).trans (h₀.bound 0)
    refine ⟨smaller_size h₀ le_rfl (le_mul_of_one_le_left hm
      (le_add_of_nonneg_left (by positivity))),hf.cont,?_⟩
    intro h ξ hh hx v
    rw [Real.rpow_zero,mul_one]
    exact inc_size h₀ (hx.trans hh.2) v
  | succ n ih =>
    have h₀ : Size k₀ M f := (hr [] (fits_nil _) (by simp)).2
    have hm := (abs_nonneg _).trans (h₀.bound 0)
    exact ⟨smaller_size h₀ le_rfl (le_mul_of_one_le_left hm
      (le_add_of_nonneg_left (by positivity))),hf.c1,fun _ hx => ih (hr.lower hx) (hf.along hx)⟩

theorem Ready.shape (hr : Ready (n+1) k₀ d M f) (hf : Fast f) :
    Shape k₀ n (((2^k₀+1)*M)*(2^k₀)^n) f :=
  of_jet (hr.holder hf).jet

theorem Family.ready (H : Family n k₀ d R Z f) (hd : Margin d) (hz : 1 ≤ Z) (hj : j ≤ k₀) :
    Ready (n+1) j d (2*R*Z) f := by
  intro xs hw hn
  have h₀ := Nat.le_of_lt_succ hn
  have h₁ := H.smooth hd hz hw h₀
  have h₂ := (H.fields hd hz hw h₀).2.1
  have hR := H.positive
  exact ⟨h₁,smaller_size h₂ hj (mul_le_mul_of_nonneg_right
    (by linarith) (zero_le_one.trans hz))⟩


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
