import FengWangKac.BoltzmannHSUxDuality
import FengWangKac.BoltzmannExhaustion
import FengWangKac.BoltzmannLongFixed

/-! # Contiguity of physical particle laws with respect to the moving tensor product -/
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
/-- All events negligible under the independent sample are negligible under
the particle law. No symmetry of the events is imposed. -/
def Contiguous (X : ∀ n, State n) (g : Velocity → ℝ) :=
  ∀ E : ∀ n, Set (Configuration n), (∀ n, MeasurableSet (E n)) →
    Tendsto (fun n => ∫ V in E n, tensorDensity g V) atTop (𝓝 0) →
    Tendsto (fun n => ∫ V in E n, X n V) atTop (𝓝 0)

variable {D₀ : Set (Configuration n)} {X₀ : State n}

theorem event_terminal (hm : MeasurableSet D₀) (K : ℝ) :
    ∃ B₀ : Terminal n, ∀ F : Configuration n → ℝ,
      (∫ V, F V * B₀.test V) =
        Boltzmann.retained (lowEnergy K n) (D₀.indicator F) := by
  let B := lowEnergy K n
  let E := B ∩ D₀
  have hb := lowEnergy_sector K n
  have he : MeasurableSet E := hb.measurable.inter hm
  have hf : volume E ≠ ∞ := (measure_mono (show E ⊆ B from inter_subset_left)).trans_lt
    (lt_top_iff_ne_top.mpr hb.finite) |>.ne
  have hi := memLp_indicator_const 2 he (1:ℝ) (μ := volume) (Or.inr hf)
  let x : State n := hi.toLp _
  have ha : ⇑x =ᵐ[volume] E.indicator (fun _ => (1:ℝ)) := hi.coeFn_toLp
  have hl : 0 ≤ x := (Lp.coeFn_nonneg _).mp (ha.mono fun V hv =>
    (indicator_nonneg (fun _ _ => zero_le_one) V).trans_eq hv.symm)
  have hu : x ≤ hb.constant 1 := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha,hb.constant_ae 1] with V hx hy
    rw [hx,hy]
    by_cases hv : V ∈ lowEnergy K n <;> by_cases hd : V ∈ D₀ <;> simp [E,B,hv,hd]
  refine ⟨⟨x,hl,K,hu⟩,fun F => integral_congr_ae ?_⟩
  filter_upwards [ha] with V hx
  rw [hx]
  by_cases hv : V ∈ lowEnergy K n <;> by_cases hd : V ∈ D₀ <;> simp [E,B,hv,hd]

theorem event_probe (hm : MeasurableSet D₀) (hi : 2 ≤ n → Integrable (X₀ : Configuration n → ℝ))
    (hg : PositiveDensity g) :
    ∃ B₀ : Terminal n, 2 ≤ n →
      (0 ≤ ∫ V, tensorDensity g V * B₀.test V) ∧
      (∫ V, tensorDensity g V * B₀.test V) ≤ (∫ V in D₀, tensorDensity g V) ∧
      dist (∫ V in D₀, X₀ V) ⟪X₀,B₀.test⟫_ℝ ≤ fraction n := by
  by_cases hn : 2 ≤ n
  · have ht := retained_limit hn ((hi hn).indicator hm)
    obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp ht _ (fraction_range n).1)).exists
    obtain ⟨B₀,hb⟩ := event_terminal hm j
    refine ⟨B₀,fun _ => ?_⟩
    rw [pairing,hb,hb,Boltzmann.retained,integral_indicator (lowEnergy_sector j n).measurable]
    have hp : ∀ V : Configuration n, 0 ≤ D₀.indicator (tensorDensity g) V :=
      indicator_nonneg fun _ _ => (tensorDensity_pos hg.pos _).le
    refine ⟨integral_nonneg hp,?_,?_⟩
    · rw [← integral_indicator hm]
      exact setIntegral_le_integral ((tensorDensity_integrable hg.integrable).indicator hm)
        (ae_of_all _ hp)
    rw [dist_comm,← integral_indicator hm]
    exact hj.le
  obtain ⟨B₀,_⟩ := event_terminal hm 0
  exact ⟨B₀,fun h => (hn h).elim⟩

theorem contiguous (h : S.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hT : 0 < T)
    (he : Envelope (full b γ) u T Z) :
    Contiguous (fun n => particles hf S.base.folded S.soft n T) (u T) := by
  intro E hm hh
  let X := fun n => particles hf S.base.folded S.soft n T
  have hi (n) (hn : 2 ≤ n) : Integrable (X n : Configuration n → ℝ) :=
    (LongTime.law hf S.base.folded S.soft hn hT.le).integrable
  choose B₀ hB using fun n => event_probe (hm n) (hi n) (hp T hT.le)
  have hb := physical_transfer h hf hp hT he B₀
    (squeeze_zero' ((eventually_ge_atTop 2).mono fun n hn => (hB n hn).1)
      ((eventually_ge_atTop 2).mono fun n hn => (hB n hn).2.1) hh)
  have hl := hb.sub fraction_limit
  have hu := hb.add fraction_limit
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hz := (hB n hn).2.2
    rw [Real.dist_eq,abs_le] at hz
    unfold X at hz
    linarith only [hz.1]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz := (hB n hn).2.2
  rw [Real.dist_eq,abs_le] at hz
  exact sub_le_iff_le_add'.mp hz.2

end FengWangKac.Boltzmann.Continuation.Fluctuation
