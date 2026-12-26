import FengWangKac.KacEntropyYoungLimit

/-!
# Spatial bounds for the diagonal limit in the particle entropy law

Add a time-independent error to the normalized local production to
make it nonnegative. The error is integrable, tends to zero in integral,
and eventually vanishes at each fixed configuration. Passing to the
limit in the endpoint entropy uses the signed integrable density.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacDiagonal

variable {N : ℕ} {ψ : ℝ → ℝ} {F : Configuration N → ℝ}
  {A : Configuration N → Configuration N} {d C : ℝ}

/-- Convergence at either endpoint, including time zero. -/
theorem endpoint_limit (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hf : Integrable (fun V => F V * log (F V))) :
    Tendsto (fun n => localEntropy (localEntropyWeight ψ n) F / N)
      atTop (𝓝 (weightedEntropy ψ F)) := by
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun V => ‖F V * log (F V)‖)
    ?_ hf.norm ?_ ?_
  · exact fun n => (((localEntropyWeight_smooth hc n).continuous.aestronglyMeasurable).mul
      hf.aestronglyMeasurable)
  · intro n
    filter_upwards with V
    have hr := localEntropyWeight_range hb n V
    rw [norm_mul,Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · filter_upwards [localEntropyWeight_ae_eq ψ] with V hv
    apply tendsto_const_nhds.congr'
    filter_upwards [hv] with n hn
    rw [hn]

/-- The correction is supported on the same fixed compact set at every index. -/
def correction (ψ : ℝ → ℝ) (M : ℝ) (n : ℕ) (V : Configuration N) : ℝ :=
  M * (tsupport (ψ ∘ energy)).indicator
    (fun W => collisionForm W (fun i => particleGradient (diagonalCutoff n) i W)) V

theorem correction_int (hk : HasCompactSupport ψ) (M : ℝ) (n : ℕ) :
    Integrable (correction (N := N) ψ M n) := by
  have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
  exact ((diagonalCutoff_energy_integrable hK n).integrable_indicator hK.measurableSet).const_mul M

theorem correction_limit (hk : HasCompactSupport ψ) (M : ℝ) :
    Tendsto (fun n => ∫ V : Configuration N, correction ψ M n V) atTop (𝓝 0) := by
  have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
  simp only [correction,integral_const_mul,integral_indicator hK.measurableSet]
  simpa only [mul_zero] using (diagonalCutoff_energy_tendsto hK).const_mul M

theorem correction_zero (ψ : ℝ → ℝ) (M : ℝ) (V : Configuration N) :
    ∀ᶠ n in atTop, correction ψ M n V = 0 := by
  filter_upwards [diagonalCutoff_gradient_eventually_zero V] with n hn
  by_cases hv : V ∈ tsupport (ψ ∘ energy)
  · simp [correction,indicator_of_mem hv,collisionForm,pairCost,hn]
  · simp [correction,indicator_of_notMem hv]

/-- Corrected production. This quantity has a sign before the limiting
dissipation is known to be integrable. -/
def adjusted (ψ : ℝ → ℝ) (M : ℝ) (n : ℕ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (V : Configuration N) : ℝ :=
  localEntropyCost (localEntropyWeight ψ n) F A V / N + correction ψ M n V

theorem adjusted_nonneg (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hd : 0 < d)
    (he : ∀ᵐ V ∂volume, V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C)
    (A : Configuration N → Configuration N) (n : ℕ) :
    0 ≤ᵐ[volume] adjusted ψ (localEntropyYoungConstant d C) n F A := by
  filter_upwards [localEntropyCost_young_ae A hN hc hb hd zero_lt_one n he] with V hv
  simpa only [sub_self,zero_mul,div_one] using hv

theorem adjusted_int (hk : HasCompactSupport ψ) {n : ℕ}
    (hi : Integrable (localEntropyCost (localEntropyWeight ψ n) F A)) (M : ℝ) :
    Integrable (adjusted ψ M n F A) :=
  (hi.div_const (N : ℝ)).add'' (correction_int hk M n)

theorem integral_adjusted (hk : HasCompactSupport ψ) {n : ℕ}
    (hi : Integrable (localEntropyCost (localEntropyWeight ψ n) F A)) (M : ℝ) :
    (∫ V, adjusted ψ M n F A V) =
      (∫ V, localEntropyCost (localEntropyWeight ψ n) F A V) / N +
        ∫ V : Configuration N, correction ψ M n V := by
  unfold adjusted
  rw [integral_add (hi.div_const (N : ℝ)) (correction_int hk M n),integral_div]

theorem adjusted_ae_limit (hc : ContDiff ℝ ∞ ψ) (M : ℝ)
    (F : Configuration N → ℝ) (A : Configuration N → Configuration N) :
    ∀ᵐ V ∂volume, Tendsto (fun n => adjusted ψ M n F A V) atTop
      (𝓝 (ψ (energy V) * dissipationDensity F A V)) := by
  filter_upwards [localEntropyCost_ae_eq hc F A] with V hv
  apply tendsto_const_nhds.congr'
  filter_upwards [hv,correction_zero ψ M V] with n hn hz
  rw [adjusted,hn,hz,add_zero]

/-- This limit is used only after Fatou has established spatial
integrability of the weighted dissipation on the time slice. -/
theorem adjusted_integral_limit (hN : 0 < N) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hd : 0 < d)
    (he : ∀ᵐ V ∂volume, V ∈ tsupport (ψ ∘ energy) → d ≤ F V ∧ F V ≤ C)
    (hi : Integrable (fun V => ψ (energy V) * dissipationDensity F A V))
    (hj : ∀ n, Integrable (localEntropyCost (localEntropyWeight ψ n) F A)) (M : ℝ) :
    Tendsto (fun n => ∫ V, adjusted ψ M n F A V) atTop (𝓝 (weightedLoss ψ F A)) := by
  have h := (localEntropyCost_tendsto hN hc hk hb hd he hi hj).add
    (correction_limit (N := N) hk M)
  rw [add_zero] at h
  exact h.congr fun n => (integral_adjusted hk (hj n) M).symm

end FengWangKac.KacDiagonal
