import FengWangKac.BoltzmannFullRangeClosed

/-! # Strong convergence of both the density and its time derivative on unbounded regular sets -/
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

theorem unshift (N : ℕ) (h : Strongly E (fun n => flows (n+N)) u) :
    Strongly E flows u := by
  intro k d ε hε
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h k d ε hε)
  filter_upwards [eventually_ge_atTop (A+N)] with n hn t ht
  have he := hA (n-N) (by omega) t ht
  dsimp only at he
  rwa [Nat.sub_add_cancel (by omega : N ≤ n)] at he

/-- The closed set of times may include a whole half-line. All polynomial
weights and all spatial orders are allowed. -/
theorem closed_convergence (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsClosed E) (he : E ⊆ smoothTimes u) :
    Strongly E (S.path ∘ φ) (version S φ) ∧
      Strongly E (rates S φ) (op b γ (version S φ) (version S φ)) := by
  obtain ⟨N,hN⟩ := closed_family hν hb h hc he
  let ψ := fun n => φ (n+N)
  have hu := shifted_values hν hb h he N
  have hp := hN.uniform hu
  have ht : E ⊆ Ici 0 := fun t ht => (show 0 < t from (he ht).1).le
  have hm : Strongly E (S.path ∘ ψ) (version S φ) := by
    refine hN.strongly hp ?_
    intro ε hε
    obtain ⟨M,hM,hm,hz⟩ := hN.bound hu 4 2
    obtain ⟨δ,hδ,hd⟩ := uniform_of_distance (add_nonneg hM hM) hε
    filter_upwards [global_distance (shifted (version_limit h) N) hb hδ] with n hn t hτ
    exact hd (shape_sub (hm n t hτ) (hz t hτ)) (hn t (ht hτ))
  have hq : Strongly E (rates S ψ) (op b γ (version S φ) (version S φ)) := by
    refine hN.rate_bounds.strongly (hp.op hp S.base.folded S.soft) ?_
    intro ε hε
    filter_upwards [hN.error ht (shifted h N) (half_pos hε),
      hm.fixed hN hp S.base.folded S.soft (half_pos hε)] with n hn hh t hτ v
    exact (abs_sub_le _ _ _).trans ((add_le_add (hn t hτ v) (hh t hτ v)).trans_eq (add_halves _))
  exact ⟨unshift N hm,unshift N hq⟩

theorem half_line (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    ∃ T > (0:ℝ), Ici T ⊆ smoothTimes u ∧ Uniform (Ici T) (version S φ) ∧
      Strongly (Ici T) (S.path ∘ φ) (version S φ) ∧
      Strongly (Ici T) (rates S φ) (op b γ (version S φ) (version S φ)) := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨T,hT,M,_,hM⟩ := TailRegularity.eventual h hb hc
  have he : Ici T ⊆ smoothTimes u :=
    fun t ht => ⟨hT.trans_le ht,fun hs => hs.2 (hM t ht).1⟩
  exact ⟨T,hT,he,closed_bounds hν hb h isClosed_Ici he,
    closed_convergence hν hb h isClosed_Ici he⟩

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
