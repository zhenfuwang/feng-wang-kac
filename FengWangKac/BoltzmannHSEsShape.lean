import FengWangKac.BoltzmannHSErLead

/-! # Difference quotients in polynomially weighted classes -/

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
def Fast (f : Velocity → ℝ) := ∀ k i, ∃ M, Shape k i M f

theorem Fast.cont (hf : Fast f) : Continuous f := by
  obtain ⟨_,h⟩ := hf 0 1
  exact h.continuous

theorem Fast.c1 (hf : Fast f) : ContDiff ℝ 1 f := by
  obtain ⟨_,h⟩ := hf 0 2
  exact h.c1

theorem Fast.along (hf : Fast f) (hx : ‖ξ‖ ≤ 1) :
    Fast (HigherOrder.along ξ f) := by
  intro k i
  obtain ⟨M,h⟩ := hf k (i+2)
  exact ⟨M,(h.component hx).mono le_rfl (by omega) le_rfl⟩

theorem Fast.dirs (hf : Fast f) (hw : Fits xs 1) :
    Fast (directions xs f) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    rw [directions]
    exact ih (hf.along (fits_cons.mp hw).1) (fits_cons.mp hw).2

theorem Fast.increment (hf : Fast f) (hx : ‖ξ‖ ≤ 1) : Fast (inc ξ f) := by
  intro k i
  obtain ⟨M,h⟩ := hf k (i+1)
  exact ⟨_,h.step hx⟩

theorem Fast.slide (hf : Fast f) (hx : ‖ξ‖ ≤ 1) : Fast (Decay.translate ξ f) := by
  intro k i
  obtain ⟨M,h⟩ := hf k i
  exact ⟨_,h.shift hx⟩

theorem Fast.second (hf : Fast f) : ∃ M, Second 8 f M := by
  obtain ⟨M,h⟩ := hf 8 2
  exact ⟨M,h.second⟩

theorem Fast.add (hf : Fast f) (hg : Fast g) : Fast (f+g) := by
  intro k i
  obtain ⟨K,h₁⟩ := hf k i
  obtain ⟨L,h₂⟩ := hg k i
  exact ⟨_,h₁.add h₂⟩

theorem Fast.pair (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ) (hb : b.Folded) :
    Fast (Decay.collision (full b γ) f g) := by
  intro k i
  obtain ⟨K,h₁⟩ := hf (2*(k+4)) (i+2)
  obtain ⟨L,h₂⟩ := hg (2*(k+4)) (i+2)
  exact ⟨_,(h₁.bilinear h₂ hb hγ (by omega)).mono (by omega) le_rfl le_rfl⟩

theorem shape_gap (hf : Shape 8 4 M f) (hx : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1) :
    Shape 8 2 (M*p) (ClassicalUpgrade.diff ξ p f - along ξ f) := by
  intro xs hw hn v
  have h₀ := hf.mono le_rfl (show 2 ≤ 4 by decide) le_rfl
  obtain ⟨t,ht,he⟩ := branch_mean h₀.c1 hp.1 ξ xs v
  have ht' := (displacement hx ht.1.le).trans ht.2.le
  have hi := ((hf.component hx).step (ht'.trans hp.2)).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left ht' hf.nonneg)
  have h₁ := hi hw hn v
  rw [branch_inc] at h₁
  rw [branch,← branch_inc] at he
  rw [branch_minus,Pi.sub_apply,branch_quotient,he,mul_div_cancel_left₀ _ hp.1.ne']
  exact h₁

theorem quotient_bound (hf : Shape 8 4 M f) (hx : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1) :
    Shape 8 2 M (ClassicalUpgrade.diff ξ p f) := by
  have hh := displacement hx hp.1.le
  have h₀ := hf.mono le_rfl (show 3 ≤ 4 by decide) le_rfl
  intro xs hw hn v
  have hi := ((h₀.step (hh.trans hp.2)).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left hh hf.nonneg)) hw hn v
  rw [branch_quotient,abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1]
  exact hi.trans_eq (by ring)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
