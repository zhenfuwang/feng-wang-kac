import FengWangKac.BoltzmannSector
import FengWangKac.BoltzmannRelativeChain
import FengWangKac.BoltzmannSlope

/-! # A moving product reference on a bounded invariant set -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

/-- Local bounds at a time of differentiability. Slopes only concern velocities
in the ball that can occur in the selected region. -/
structure ReferenceAt (u : ℝ → Velocity → ℝ) (A : Velocity → ℝ) (t R C : ℝ) : Prop where
  nonneg : 0 ≤ C
  density : ∀ᶠ s in 𝓝 t, PositiveDensity (u s)
  logarithm : ∀ᶠ s in 𝓝 t, ∀ v, ‖v‖ ≤ R → |log (u s v)| ≤ C
  slope_bound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ v ∂volume, ‖v‖ ≤ R →
    |slope (fun r => log (u r v)) t s| ≤ C
  measurable : Measurable A
  bound : ∀ v, ‖v‖ ≤ R → |A v| ≤ C
  derivative : ∀ᵐ v ∂volume, ‖v‖ ≤ R → HasDerivAt (fun s => log (u s v)) (A v) t

def localSum (S : Set (Configuration n)) (A : Velocity → ℝ) :=
  S.indicator (fun V => ∑ i, A (V i))

theorem ae_all_labels {P : Velocity → Prop} (hp : ∀ᵐ v ∂volume, P v) :
    ∀ᵐ V : Configuration n ∂volume, ∀ i, P (V i) :=
  Filter.eventually_all.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
      (i := i)).eventually hp

theorem log_tensor (hf : PositiveDensity f) (V : Configuration n) :
    log (tensorDensity f V) = ∑ i, log (f (V i)) :=
  log_prod _ _ (fun _ _ => (hf.pos _).ne')

theorem label_bound (V : Configuration n) (h : ∀ i, |A (V i)| ≤ C) :
    |∑ i, A (V i)| ≤ n*C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem localSum_L2 (hs : Sector S R) (hm : Measurable A)
    (hb : ∀ v, ‖v‖ ≤ R → |A v| ≤ C) : MemLp (localSum S A) 2 := by
  have he : Measurable (localSum S A) := (Finset.measurable_sum _ fun i _ =>
    hm.comp (measurable_pi_apply i)).indicator hs.measurable
  apply memLp_supported (B := n*C) hs.measurable hs.finite he.aestronglyMeasurable
  filter_upwards with V
  by_cases hv : V ∈ S
  · rw [localSum,indicator_of_mem hv,indicator_of_mem hv,Real.norm_eq_abs]
    exact label_bound V fun i => hb _ (hs.bounded V hv i)
  simp [localSum,hv]

theorem localLog_L2 (hs : Sector S R) (hf : PositiveDensity f)
    (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C) :
    MemLp (localLog S (tensorDensity f)) 2 := by
  have hm : AEStronglyMeasurable (localLog S (tensorDensity f)) volume :=
    (tensorDensity_integrable hf.integrable).1.aemeasurable.log.aestronglyMeasurable.indicator
      hs.measurable
  apply memLp_supported (B := n*C) hs.measurable hs.finite hm
  filter_upwards with V
  by_cases hv : V ∈ S
  · rw [localLog,indicator_of_mem hv,indicator_of_mem hv,Real.norm_eq_abs,log_tensor hf]
    exact label_bound (A := fun v => log (f v)) V fun i => hb _ (hs.bounded V hv i)
  simp [localLog,hv]

theorem tensor_floor (hs : Sector S R) (hf : PositiveDensity f)
    (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C) {V : Configuration n} (hv : V ∈ S) :
    tensorDensity f V ∈ Icc (exp (-(n*C))) (exp (n*C)) := by
  have he := label_bound (A := fun v => log (f v)) V fun i => hb _ (hs.bounded V hv i)
  rw [← log_tensor hf] at he
  have hp := tensorDensity_pos hf.pos V
  exact ⟨(le_log_iff_exp_le hp).mp (abs_le.mp he).1,(log_le_iff_le_exp hp).mp (abs_le.mp he).2⟩

end FengWangKac.Boltzmann
