import FengWangKac.BoltzmannHSUafWindow

/-! # Finite temporal Fisher information of every viscosity solution -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



open StrongLimit
variable {b' : Angular} {se : ℕ → Velocity → ℝ} {W₁ W₂ : Rate}

def timeScore (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (z : ℝ × Velocity) :=
  (flux b γ (u z.1) z.2)^2 / u z.1 z.2

theorem timeScore_nonneg (H : S.Limit φ u) (ht : 0 ≤ t) (v : Velocity) :
    0 ≤ timeScore b γ u (t,v) :=
  div_nonneg (sq_nonneg _) ((H.density t ht).nonneg _)

theorem discrepancy_limit (S : Scheme b γ f) (u : ℝ → Velocity → ℝ) (hT : 0 ≤ T)
    {z : ℝ × Velocity} (hz : z.1 ∈ Ioo 0 T)
    (hs : Tendsto (fun n => discrepancy S u (φ n) z) atTop (𝓝 0)) :
    Tendsto (fun n => action (velocity (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n)))
      (S.path (φ n)) z) atTop (𝓝 (timeScore b γ u z)) := by
  have hu : Tendsto (fun n => S.path (φ n) z.1 z.2) atTop (𝓝 (u z.1 z.2)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => dist_nonneg)
        (fun n => ?_))
    rw [Real.dist_eq]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hq : Tendsto (fun n =>
      softQ (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) z.1) z.2) atTop
      (𝓝 (flux b γ (u z.1) z.2)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => dist_nonneg)
        (fun n => ?_))
    rw [Real.dist_eq]
    exact le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨c,hc,A,_,hl⟩ := Partial.scheme_floor S hT
  have hp := (show 0 < bell c A z.2 from mul_pos hc (exp_pos _)).trans_le
    (ge_of_tendsto hu (Eventually.of_forall fun n => hl (φ n) _ (Ioo_subset_Icc_self hz) z.2))
  have hh := ((hq.pow 2).div hu hp.ne').abs
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)] at hh
  exact hh

/-- On every bounded time window the squared time speed of the square root
is integrable, with a bound stable under passage to every viscosity subsequence.
The normalization here is four times the squared speed. -/
theorem temporal_fisher (S : Scheme b γ f) (hT : 0 < T) :
    ∃ K > (0:ℝ), ∀ ⦃φ u⦄, S.Limit φ u → Expected (window T) (timeScore b γ u) K := by
  obtain ⟨K,hK,h⟩ := scheme_energy S hT
  refine ⟨K,hK,fun φ u H => ?_⟩
  obtain ⟨η,_,he⟩ := subsequence H hT.le
  refine expected_limit (fun n => h (φ (η n))) (fun _ _ => abs_nonneg _) ?_
  filter_upwards [he,window_time T] with z hz ht
  exact discrepancy_limit (φ := fun n => φ (η n)) S u hT.le ht hz

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
