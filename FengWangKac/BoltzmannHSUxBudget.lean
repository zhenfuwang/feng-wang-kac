import FengWangKac.BoltzmannHSUxPenalty

/-! # Vanishing integrated tail costs for a rough limit trajectory -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
theorem pair_move (W : Rate) (f : Velocity → ℝ) :
    W.pair.move (product f f) = Viscosity.difference f := by
  funext x
  rw [Jump.move,Rate.pair_target]
  rfl

theorem pair_finite (h : S.Limit φ u) (ht : 0 ≤ t) : PairIntegrable (full b γ) (u t) :=
  by
    rw [PairIntegrable,pair_move]
    change Integrable (Viscosity.difference (u t)) (full b γ).law
    exact (h.flux_bound ht).integrable.mono'
      (difference_meas (h.density t ht).measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem canonical (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t)) :
    Centered (hp.law : Measure Velocity) (centered (full b γ) (u t)) :=
  centered_law (pair_finite h ht) hp (h.density t ht).measurable

theorem SquareAt.mem (h : SquareAt W f R) (hp : PositiveDensity f) (hm : Measurable f) :
    MemLp (centered W f) 2 ((hp.law : Measure Velocity).prod (hp.law : Measure Velocity)) :=
  (memLp_two_iff_integrable_sq (measurable_centered hp hm W).aestronglyMeasurable).mpr
    (show Expected _ _ _ from h).integrable

theorem SquareAt.bound (h : SquareAt W f R) (hp : PositiveDensity f) :
    (∫ z, centered W f z ^ 2 ∂(hp.law : Measure Velocity).prod (hp.law : Measure Velocity)) ≤ R^2 :=
  (show Expected _ _ _ from h).le

theorem penalty_bound (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hR : 0 < R) (hs : SquareAt (full b γ) (u t) R) (hn : 2 ≤ n) (r : ℕ) :
    ‖penalty (full b γ) n r (u t) R‖ ≤ 2 * R := by
  rw [Real.norm_eq_abs,penalty_eq _ hp]
  exact error_bound (canonical h ht hp) (hs.mem hp (h.density t ht).measurable) r
    hR (hs.bound hp) hn

theorem penalty_limit (h : S.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hR : 0 < R) (hs : SquareAt (full b γ) (u t) R) (hr : 2 ≤ r) :
    Tendsto (fun n => penalty (full b γ) n r (u t) R) atTop (𝓝 0) := by
  simp only [penalty_eq _ hp]
  exact error_limit hr (canonical h ht hp) (hs.mem hp (h.density t ht).measurable)
    hR (hs.bound hp)

namespace Envelope

variable (he : Envelope (full b γ) u T Z) (h : S.Limit φ u)
  (hp : ∀ t ≥ 0, PositiveDensity (u t))
include he h hp

theorem dominated (hn : 2 ≤ n) (r : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖penalty (full b γ) n r (u t) (Z t)‖ ≤ 2 * Z t := by
  filter_upwards [he.positive,he.square,ae_restrict_mem measurableSet_Ioc] with t hZ hs ht
  exact penalty_bound h ht.1.le (hp t ht.1.le) hZ hs hn r

theorem price_integrable (hn : 2 ≤ n) (r : ℕ) :
    IntegrableOn (fun t => penalty (full b γ) n r (u t) (Z t)) (Ioc 0 T) :=
  (Integrable.const_mul he.integrable 2).mono'
    (penalty_meas _ h.joint he.measurable n r).aestronglyMeasurable (he.dominated h hp hn r)

theorem price_limit (hr : 2 ≤ r) :
    Tendsto (fun n => ∫ t in Ioc 0 T, penalty (full b γ) n r (u t) (Z t)) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := volume.restrict (Ioc 0 T)) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (penalty_meas _ h.joint he.measurable n r).aestronglyMeasurable)
    ((eventually_ge_atTop 2).mono fun _ hn => he.dominated h hp hn r)
    (Integrable.const_mul he.integrable 2) ?_
  filter_upwards [he.positive,he.square,ae_restrict_mem measurableSet_Ioc] with t hZ hs ht
  exact penalty_limit h ht.1.le (hp t ht.1.le) hZ hs hr

end Envelope

end FengWangKac.Boltzmann.Continuation.Fluctuation
