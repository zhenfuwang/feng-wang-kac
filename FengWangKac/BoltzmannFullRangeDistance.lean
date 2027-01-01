import FengWangKac.BoltzmannUniformInteriorStrip

/-! # Uniform L1 convergence of the approximation over the entire half-line -/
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

theorem late_distance (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hδ : 0 < δ) :
    ∃ T > (0:ℝ), ∀ n, ∀ t ≥ T, velocityL1 (S.path n t) (equilibriumDensity f) ≤ δ := by
  obtain ⟨T,hT,ht⟩ := S.relaxation hb (show 0 < δ^2/2 by positivity)
  obtain ⟨_,_,_,_,hth⟩ := thermal_stationary S.heat (bulk f)
  refine ⟨T,hT,fun n t ht' => ?_⟩
  obtain ⟨_,_,_,_,_,hz⟩ := S.slice n (hT.le.trans ht')
  exact (LongTime.pinsker hz hth).trans ((Real.sqrt_le_iff).mpr
    ⟨hδ.le,by unfold equilibriumDensity at ht; linarith only [ht n t ht']⟩)

theorem global_distance (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, velocityL1 (S.path (φ n) t) (u t) ≤ δ := by
  obtain ⟨T,hT,ht⟩ := late_distance S hb (half_pos hδ)
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((h.relaxes hb).2.eventually (ge_mem_nhds (half_pos hδ)))
  filter_upwards [uniform_distance h hδ (max A T)] with n hn t h₀
  rcases le_total t (max A T) with hh|hh
  · exact hn t ⟨h₀,hh⟩
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hh
  have hf : Integrable (equilibriumDensity f) := (thermal_density S.heat _).integrable
  have hs := (S.positive (φ n) h₀).integrable
  have hu := (h.density t h₀).integrable
  rw [← dist_embed hs hu]
  refine (dist_triangle_right _ _ (embed (equilibriumDensity f))).trans ?_
  rw [dist_embed hs hf,dist_embed hu hf]
  exact (add_le_add (ht _ _ hb') (hA t ha)).trans_eq (add_halves δ)

theorem shifted (h : S.Limit φ u) (N : ℕ) :
    S.Limit (fun n => φ (n+N)) u := by
  have hs : StrictMono (fun n : ℕ => n+N) := fun _ _ hn => Nat.add_lt_add_right hn N
  exact ⟨h.strict.comp hs,h.initial,h.joint,h.density,
    fun t ht => (h.pointwise t ht).mono fun _ hv => hv.comp hs.tendsto_atTop,
    fun t ht => (h.strong t ht).comp hs.tendsto_atTop⟩

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
