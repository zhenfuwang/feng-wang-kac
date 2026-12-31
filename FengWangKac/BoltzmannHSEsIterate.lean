import FengWangKac.BoltzmannHSEsDerivative

/-! # Extraction of the principal term from arbitrary spatial derivatives -/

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
theorem add_dirs (hf : Fast f) (hg : Fast g) (hw : Fits xs 1) :
    directions xs (f+g) = directions xs f + directions xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hw'⟩ := fits_cons.mp hw
    have he : along x (f+g) = along x f + along x g := by
      funext v
      rw [along,fderiv_add (hf.c1.differentiable le_rfl v) (hg.c1.differentiable le_rfl v)]
      rfl
    simp only [directions,he,ih (hf.along hx) (hg.along hx) hw']

theorem inc_add (f g : Velocity → ℝ) (ξ v : Velocity) :
    inc ξ (f+g) v = inc ξ f v + inc ξ g v := by
  simp only [inc,Pi.add_apply]
  ring

theorem derivative_sum (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ)
    (hb : b.Folded) (hw : Fits xs 1) (ξ v : Velocity)
    (he : ∀ ys zs, Fits ys 1 → Fits zs 1 → ys.length+zs.length = xs.length →
      2*inc ξ (Decay.collision (full b γ) (directions ys f) (directions zs g)) v ≤ K) :
    2*inc ξ (directions xs (Decay.collision (full b γ) f g)) v ≤ 2^xs.length*K := by
  induction xs generalizing f g with
  | nil =>
    simpa only [directions,List.length_nil,pow_zero,one_mul] using he [] [] (fits_nil _) (fits_nil _) rfl
  | cons x xs ih =>
    obtain ⟨hx,hw'⟩ := fits_cons.mp hw
    have hf' := hf.along hx
    have hg' := hg.along hx
    have h₁ := ih hf' hg hw' (fun ys zs hy hz h =>
      he (x::ys) zs (fits_cons.mpr ⟨hx,hy⟩) hz (by simp only [List.length_cons]; omega))
    have h₂ := ih hf hg' hw' (fun ys zs hy hz h =>
      he ys (x::zs) hy (fits_cons.mpr ⟨hx,hz⟩) (by simp only [List.length_cons]; omega))
    rw [directions,hf.product hg hγ hb hx,
      add_dirs (hf'.pair hg hγ hb) (hf.pair hg' hγ hb) hw',inc_add,List.length_cons,pow_succ]
    linarith only [h₁,h₂]

theorem derivative_lead (hf : Fast f) (hg : Fast g) (hγ : VerySoft γ)
    (hb : b.Folded) (hw : Fits xs 1) (ξ v : Velocity) (hK : 0 ≤ K)
    (he : ∀ ys zs, Fits ys 1 → Fits zs 1 → ys.length+zs.length = xs.length →
      0 < zs.length →
      2*inc ξ (Decay.collision (full b γ) (directions ys f) (directions zs g)) v ≤ K) :
    2*inc ξ (directions xs (Decay.collision (full b γ) f g)) v ≤
      2*inc ξ (Decay.collision (full b γ) (directions xs f) g) v + 2^xs.length*K := by
  induction xs generalizing f with
  | nil =>
    simpa only [directions,List.length_nil,pow_zero,one_mul] using
      le_add_of_nonneg_right (a := 2*inc ξ (Decay.collision (full b γ) f g) v) hK
  | cons x xs ih =>
    obtain ⟨hx,hw'⟩ := fits_cons.mp hw
    have hf' := hf.along hx
    have hg' := hg.along hx
    have h₁ := ih hf' hw' (fun ys zs hy hz h hn =>
      he (x::ys) zs (fits_cons.mpr ⟨hx,hy⟩) hz (by simp only [List.length_cons]; omega) hn)
    have h₂ := derivative_sum hf hg' hγ hb hw' ξ v (K := K) (fun ys zs hy hz h =>
      he ys (x::zs) hy (fits_cons.mpr ⟨hx,hz⟩)
        (by simp only [List.length_cons]; omega) (by simp))
    rw [directions,hf.product hg hγ hb hx,
      add_dirs (hf'.pair hg hγ hb) (hf.pair hg' hγ hb) hw',inc_add,List.length_cons,pow_succ,
      directions]
    linarith only [h₁,h₂]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
