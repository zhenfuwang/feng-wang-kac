import FengWangKac.KacWeightedEntropy

/-!
# Compact approximation of an energy multiplier

A fixed left cutoff is identically one on the range of the energy.
The right cutoff expands with the index. This gives compact support on
the whole real line, monotonicity on the energy range and eventual
equality with the original multiplier at every configuration.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.ParticleEntropyLimit

variable {N : ℕ} {ψ : ℝ → ℝ}

/-- Compactly supported approximation on the energy half-line. -/
def truncate (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ψ x * smoothTransition (1 + x) * smoothTransition (n + 1 - x)

theorem smooth (hc : ContDiff ℝ ∞ ψ) (n : ℕ) : ContDiff ℝ ∞ (truncate ψ n) :=
  (hc.mul (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem compact (ψ : ℝ → ℝ) (n : ℕ) : HasCompactSupport (truncate ψ n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := n + 1))
  intro x hx
  change truncate ψ n x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by rw [truncate, smoothTransition.zero_of_nonpos
      (by linarith : 1 + x ≤ 0), mul_zero, zero_mul])
  · by_contra! h
    exact hx (by rw [truncate, smoothTransition.zero_of_nonpos
      (by linarith : (n : ℝ) + 1 - x ≤ 0), mul_zero])

private theorem on_halfline (ψ : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    truncate ψ n x = ψ x * smoothTransition (n + 1 - x) := by
  rw [truncate, smoothTransition.one_of_one_le (le_add_of_nonneg_right hx), mul_one]

theorem range (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    truncate ψ n x ∈ Icc 0 1 := by
  rw [on_halfline ψ n hx]
  exact ⟨mul_nonneg (hb x hx).1 (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (hb x hx).1 (smoothTransition.le_one _)).trans (hb x hx).2⟩

theorem mono (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) {x : ℝ} (hx : 0 ≤ x) :
    Monotone fun n => truncate ψ n x := by
  intro n m hnm
  change truncate ψ n x ≤ truncate ψ m x
  rw [on_halfline ψ n hx, on_halfline ψ m hx]
  apply mul_le_mul_of_nonneg_left _ (hb x hx).1
  apply smoothTransition.monotone
  gcongr

theorem eventual (ψ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, truncate ψ n x = ψ x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  rw [on_halfline ψ n hx, smoothTransition.one_of_one_le
    (by linarith : 1 ≤ (n : ℝ) + 1 - x), mul_one]

theorem energy_nonneg (V : Configuration N) : 0 ≤ energy V :=
  (Nat.cast_nonneg N).trans (energy_ge_count V)

theorem weighted_integrable {g : Configuration N → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hi : Integrable g) :
    Integrable (fun V => ψ (energy V) * g V) := by
  refine hi.bdd_mul' (hc.continuous.comp contDiff_energy.continuous).aestronglyMeasurable
    (c := 1) ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (hb _ (energy_nonneg V)).1]
  exact (hb _ (energy_nonneg V)).2

/-- This single dominated convergence argument applies to the signed
endpoint integrands and to each integrable dissipation slice. -/
theorem integral_limit {g : Configuration N → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hi : Integrable g) :
    Tendsto (fun n => ∫ V, truncate ψ n (energy V) * g V) atTop
      (𝓝 (∫ V, ψ (energy V) * g V)) := by
  refine tendsto_integral_of_dominated_convergence (fun V => ‖g V‖)
    (fun n => (weighted_integrable (smooth hc n) (range hb n) hi).aestronglyMeasurable)
    hi.norm ?_ ?_
  · intro n
    filter_upwards with V
    have hv := range hb n _ (energy_nonneg V)
    rw [norm_mul, Real.norm_of_nonneg hv.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hv.2
  · filter_upwards with V
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual ψ (energy_nonneg V)] with n hn
    rw [hn]

theorem entropy_limit {P : Configuration N → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hi : Integrable (fun V => P V * log (P V))) :
    Tendsto (fun n => weightedEntropy (truncate ψ n) P) atTop (𝓝 (weightedEntropy ψ P)) :=
  (integral_limit hc hb hi).div_const _

end FengWangKac.ParticleEntropyLimit
