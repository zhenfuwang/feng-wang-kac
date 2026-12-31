import FengWangKac.BoltzmannHSUaqImpact

/-! # One-sided convergence at a prescribed cutoff with error independent of the smoothing radius -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
theorem flow_raw (W : Rate) (h ψ : Velocity → ℝ) :
    flow W h ψ = ∫ e, W e * motion h ψ e ∂events :=
  W.pair.law_integral (motion h ψ)

theorem flow_full (hb : b.Folded)
    (hm : Measurable h) (ha : Measurable ψ)
    (hi : Integrable (motion h ψ) (full b γ).law) :
    Tendsto (fun j => flow (approximate b γ j) h ψ) atTop
      (𝓝 (flow (full b γ) h ψ)) := by
  simp only [flow_raw]
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun m => (fraction_range m).1⟩
  have hh : Integrable (fun e => full b γ e * motion h ψ e) events :=
    (full b γ).pair.law_integrable.mp hi
  refine tendsto_integral_of_dominated_convergence _
    (fun j => ((approximate b γ j).measurable.mul (motion_meas hm ha)).aestronglyMeasurable)
    hh.norm (fun j => ae_of_all _ fun e => ?_) (ae_of_all _ fun e => ?_)
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg ((approximate b γ j).nonneg e),
      Real.norm_of_nonneg ((full b γ).nonneg e)]
    exact mul_le_mul_of_nonneg_right (approximate_le b γ j e) (norm_nonneg _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₀.eventually (eventually_full hb γ e)] with j hj
  rw [approximate,hj]

theorem Approximable.action (hp : Approximable C)
    (hh : Density h) (hI : 0 ≤ I) (hi : FisherBound h I)
    (hγ : VerySoft γ) (hκ : VerySoft κ) (h₀ : κ < γ) (hb : FirstMoment b)
    (ha : Admissible n h ϕ δ K M) (hK : 0 ≤ K) (hj : Tame n J)
    (hd : Affordable n γ δ ε (M+1) J) (hd' : Affordable n κ δ ε (M+1) J) (m : ℕ) :
    flow (approximate b γ m) h (pull (kernel (n+1) δ) ϕ) -
      flow (full b γ) h (pull (kernel (n+1) δ) ϕ) ≤
        coefficient (K+1)*(C*(1+I^2))*tailPrice b γ κ (fraction m) := by
  have ht := flow_full hb.folded hh.measurable ha.low.meas
    ((hj.probe ha.unit hd.positive).integrable hh hγ (inverse_rough hh hi) (sq_nonneg _) hb)
  exact le_of_tendsto (tendsto_const_nhds.sub ht)
    ((eventually_ge_atTop m).mono fun _ hm =>
      hp.cutoff hh hI hi hγ hκ h₀ hb ha hK hj hd hd' hm)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
