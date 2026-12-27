import FengWangKac.BoltzmannProfileOperator

/-! # The compactness limit solves the original noncutoff equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

namespace LocalData.ApproxLimit

variable {D : LocalData b γ a f} (U : D.ApproxLimit)

theorem transfer (hm : ∫ v, dressed a f v = 1) (ht : t ∈ Icc 0 D.T) (v : Velocity) :
    (fun s => softQ b γ (U.density s) v) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => thermal a 0 v * profileCollision b γ a (U.H s) v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s ∈ Icc 0 D.T := ⟨hs.1.le,hs.2.trans ht.2⟩
  exact softQ_profile D.power D.soft D.gaussian (U.test hs') (U.slice hm hs') v

theorem solution (hm : ∫ v, dressed a f v = 1) :
    SoftSolution b γ U.density D.T a D.m (9*D.L) := by
  refine ⟨D.time_pos.le,fun _ => U.slice hm,fun v => ?_,fun v t ht => ?_⟩
  · have ht : D.T ∈ Icc 0 D.T := ⟨D.time_pos.le,le_rfl⟩
    have hi := (U.profile_equation ht v).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1,IntegrableOn] at hi ⊢
    exact (hi.const_mul _).congr (U.transfer hm ht v).symm
  rw [U.density_zero,intervalIntegral.integral_of_le ht.1,
    integral_congr_ae (U.transfer hm ht v),integral_const_mul,
    ← intervalIntegral.integral_of_le ht.1,density,dressed,dressed,(U.profile_equation ht v).2,
    mul_add]

end LocalData.ApproxLimit

end FengWangKac.Boltzmann
