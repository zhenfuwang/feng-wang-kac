import FengWangKac.BoltzmannFullRangeDerivative

/-! # Relaxation of all time derivatives in all weighted velocity norms -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Smoothing
namespace FullRange
open Viscosity.ApproximationHeight
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}

theorem layer_eq (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) (v : Velocity) :
    layer u n t v = iteratedDeriv n (fun s => u s v) t := by
  induction n generalizing t with
  | zero => simp [layer]
  | succ n ih => simp only [layer,iteratedDeriv_succ,ih]

theorem orders (h : ∀ k, Order (Ioi T) u k) (n k : ℕ) :
    Order (Ioi T) (layer u n) k := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih =>
    obtain ⟨_,w,hw,ho⟩ := ih (k+1)
    refine ho.restrict (Subset.refl _) ?_
    intro t ht
    funext v
    exact ((hw t ht v).hasDerivAt (isOpen_Ioi.mem_nhds ht)).deriv.symm

theorem layers_evolve (h : ∀ k, Order (Ioi T) u k) (n : ℕ) :
    Evolves (Ioi T) (layer u n) (layer u (n+1)) := by
  obtain ⟨_,w,hw,_⟩ := orders h n 1
  intro t ht v
  have he := (hw t ht v).hasDerivAt (isOpen_Ioi.mem_nhds ht)
  simp only [layer,he.deriv]
  exact he.hasDerivWithinAt

theorem derivative_decay (h : ∀ k, Order (Ioi T) u k) (hu : Approaches u g) (n : ℕ) :
    Approaches (layer u (n+1)) 0 := by
  induction n with
  | zero =>
    exact Approaches.derivative (u := layer u 0) hu (layers_evolve h 0) (orders h 1 0).stable
  | succ n ih =>
    exact ih.derivative (layers_evolve h (n+1)) (orders h (n+2) 0).stable

theorem late_orders (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    ∃ T > (0:ℝ), ∀ n k, Order (Ioi T) (layer (version S φ) n) k := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨T,hT,hi,hu,_⟩ := half_line h hb hc
  have hp : Uniform (Ioi T) (version S φ) := by
    intro k d
    obtain ⟨M,hM,hm⟩ := hu k d
    exact ⟨M,hM,fun t ht => hm t (Ioi_subset_Ici_self ht)⟩
  have he : Evolves (Ioi T) (version S φ) (op b γ (version S φ) (version S φ)) := by
    intro t ht v
    have h₁ := hi (Ioi_subset_Ici_self ht)
    rw [← version_times hν hb h] at h₁
    rw [op,collision_self _ _ (version_density h (hT.trans (mem_Ioi.mp ht)).le)]
    exact ((classical_solution hν hb h).equation t h₁ v).hasDerivWithinAt
  exact ⟨T,hT,orders (Spacetime.equation he hp (convex_Ioi _) S.base.folded S.soft)⟩

/-- Convergence to thermal equilibrium in every Schwartz seminorm. Every
positive order time derivative tends to zero in the same topology. -/
theorem schwartz (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (k d : ℕ) (hε : 0 < ε) :
    (∀ᶠ t in atTop, Jet k d (version S φ t-equilibriumDensity f) ε) ∧
      ∀ n : ℕ, ∀ᶠ t in atTop,
        Jet k d (fun v => iteratedDeriv (n+1) (fun s => version S φ s v) t) ε := by
  obtain ⟨T,hT,ho⟩ := late_orders h hb hc
  have hv := FullRange.thermal h hb hc
  refine ⟨hv.jets k d hε,fun n => ?_⟩
  filter_upwards [(derivative_decay (u := version S φ) (ho 0) hv n).jets k d hε] with t ht
  rw [sub_zero] at ht
  simpa only [← layer_eq] using ht

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
