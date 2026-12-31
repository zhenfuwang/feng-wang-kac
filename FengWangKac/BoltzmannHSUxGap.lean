import FengWangKac.BoltzmannHSUxPrimitive

/-! # Time-integrated cutoff errors along the reference trajectory -/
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
theorem discrepancy_meas (W W' : Rate) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => discrepancy W W' (u t)) := by
  letI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair)) (ν := surface)
  have hm (U : Rate) : Measurable (fun z : ℝ × Event =>
      U z.2 * Viscosity.difference (u z.1) z.2) :=
    (U.measurable.comp measurable_snd).mul (difference_joint hu)
  exact (((hm W).sub (hm W')).norm.stronglyMeasurable.integral_prod_right'
    (ν := events)).measurable

theorem point_gap (hw : ∀ x, W' x ≤ W x) (f : Velocity → ℝ) (x : Event) :
    ‖‖W x * Viscosity.difference f x - W' x * Viscosity.difference f x‖‖ ≤
      W x * |Viscosity.difference f x| := by
  rw [norm_norm,← sub_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hw x)),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (W'.nonneg _)) (abs_nonneg _)

theorem event_price (h : S.Limit φ u) (ht : 0 ≤ t) :
    Expected events (fun x => full b γ x * |Viscosity.difference (u t) x|) (fluxPrice b γ f) := by
  have hh := h.flux_bound ht
  refine ⟨(full b γ).pair.law_integrable.mp hh.integrable,?_⟩
  exact ((full b γ).pair.law_integral (fun x => |Viscosity.difference (u t) x|)).symm.trans_le hh.le

theorem gap_bound (h : S.Limit φ u) (ht : 0 ≤ t) (hw : ∀ x, W x ≤ full b γ x) :
    ‖discrepancy (full b γ) W (u t)‖ ≤ fluxPrice b γ f :=
  (norm_integral_le_of_norm_le (event_price h ht).integrable
    (ae_of_all _ fun x => point_gap hw (u t) x)).trans (event_price h ht).le

theorem gap_integrable (h : S.Limit φ u) (T : ℝ) (hw : ∀ x, W x ≤ full b γ x) :
    IntegrableOn (fun t => discrepancy (full b γ) W (u t)) (Ioc 0 T) := by
  refine (integrableOn_const (C := fluxPrice b γ f) measure_Ioc_lt_top.ne).mono'
    (discrepancy_meas _ _ h.joint).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact gap_bound h ht.1.le hw

def approximate (b : Angular) (γ : ℝ) (j : ℕ) :=
  Boltzmann.cutoff b γ (fraction j)

theorem approximate_bounded (hb : b.Folded) (hγ : VerySoft γ) (j : ℕ) :
    (approximate b γ j).pair.Bounded (frequencyBound b γ (fraction j)) :=
  cutoff_frequency hb hγ.nonpos (fraction_range j).1
    ((fraction_range j).2.trans (by linarith [Real.two_le_pi]))

theorem approximate_le (b : Angular) (γ : ℝ) (j : ℕ) (x : Event) :
    approximate b γ j x ≤ full b γ x := cutoff_le b γ _ x

theorem gap_zero (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun j => discrepancy (full b γ) (approximate b γ j) (u t)) atTop (𝓝 0) := by
  have hd := difference_meas (h.density t ht).measurable
  have hm (W : Rate) := W.measurable.mul hd
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun j => (fraction_range j).1⟩
  conv_rhs => rw [← integral_zero (α := Event) (μ := events) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (((hm (full b γ)).sub (hm (approximate b γ j))).norm.aestronglyMeasurable))
    (event_price h ht).integrable (fun j => ae_of_all _ (point_gap (approximate_le b γ j) (u t)))
    (ae_of_all _ fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₀.eventually (eventually_full S.base.folded γ x)] with j hj
  rw [approximate,hj,sub_self,norm_zero]

theorem accumulated_gap (h : S.Limit φ u) (T : ℝ) :
    Tendsto (fun j => ∫ t in Ioc 0 T, discrepancy (full b γ) (approximate b γ j) (u t))
      atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := volume.restrict (Ioc 0 T)) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (discrepancy_meas _ _ h.joint).aestronglyMeasurable)
    (integrableOn_const (C := fluxPrice b γ f) measure_Ioc_lt_top.ne) (fun j => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact gap_bound h ht.1.le (approximate_le b γ j)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact gap_zero h ht.1.le

end FengWangKac.Boltzmann.Continuation.Fluctuation
