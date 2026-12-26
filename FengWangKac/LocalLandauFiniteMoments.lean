import FengWangKac.LocalLandauFiniteAction

/-!
# Finite moments from local Hardy bounds and mass

Induct on the moment order and test on balls of increasing radius.
At every step the moment of the previous order bounds the time
derivative uniformly in the truncation. Fatou's lemma removes the
cutoff without any assumption on the higher moments at positive times.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.FiniteCeiling
open WeakTimeMass MomentGrowth

variable {a : InitialBounds} {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {f : Velocity → ℝ} {I T M : ℝ}

private theorem fatou (hc : Continuous f) (hn : ∀ v, 0 ≤ f v) (n : ℕ)
    (hM : 0 < M) (hb : ∀ R ≥ (1:ℝ), (∫ v, test n R v * f v) ≤ M) :
    Integrable (fun v => bracket v ^ n * f v) ∧ (∫ v, bracket v ^ n * f v) ≤ M := by
  let X := fun (k : ℕ) (v : Velocity) => test n ((k:ℝ)+1) v * f v
  let Y := fun v => bracket v ^ n * f v
  have hX (k : ℕ) : Integrable (X k) ∧ (∫ v, X k v) ≤ M :=
    ⟨((test_smooth n _).continuous.mul hc).integrable_of_hasCompactSupport
      (test_compact n (by positivity)).mul_right,hb _ (by simp)⟩
  have hX' (k : ℕ) : 0 ≤ᵐ[volume] X k := ae_of_all _ fun v =>
    mul_nonneg (test_range n _ _).1 (hn v)
  have hY : 0 ≤ᵐ[volume] Y := ae_of_all _ fun v => mul_nonneg (pow_nonneg (bracket_pos v).le _) (hn v)
  have ht : ∀ᵐ v ∂volume, Tendsto (fun k => X k v) atTop (𝓝 (Y v)) := by
    filter_upwards with v
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v‖)] with k hk
    have hv : ‖v‖ ≤ (k:ℝ)+1 := hk.trans (le_add_of_nonneg_right zero_le_one)
    simp only [X,Y,test_eq,bernsteinCutoff_one (by positivity) hv,one_pow,mul_one]
  have hl : (∫⁻ v, ENNReal.ofReal (Y v)) ≤ ENNReal.ofReal M := by
    refine le_trans (le_trans (lintegral_congr_ae ?_).le (lintegral_liminf_le'
      (fun n => (hX n).1.aemeasurable.ennreal_ofReal))) ?_
    · filter_upwards [ht] with v hv
      exact (ENNReal.tendsto_ofReal hv).liminf_eq.symm
    · refine liminf_le_of_frequently_le ?_
      refine Eventually.frequently (Eventually.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hX n).1 (hX' n)]
      exact ENNReal.ofReal_le_ofReal (hX n).2
  have hy : Integrable Y := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hX n).1.aestronglyMeasurable) ht,
    (hasFiniteIntegral_iff_ofReal hY).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff hM.le).mp
    ((ofReal_integral_eq_lintegral_ofReal hy hY).trans_le hl)⟩

private theorem init_int (hi : InitialDensity a f) (n : ℕ) :
    Integrable (fun v => bracket v ^ n * f v) := by
  have hα := div_pos zero_lt_one a.gaussian_pos
  refine integrable_of_upper n hi.continuous hi.nonneg hα (A := a.L₀) (fun v => ?_)
  rw [show -(1/a.L₀) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / a.L₀ by ring]
  exact hi.gaussian v

theorem moments (h : IsClassicalLandauSolution g σ) (hi : InitialDensity a (g 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hT : 0 < T) (hI : 0 < I) (hw : ∀ s, 0 < s → s ≤ T → Data (g s) I) (n : ℕ) :
    ∃ M > (0:ℝ), ∀ t, 0 < t → t ≤ T →
      Integrable (fun v => bracket v ^ n * g t v) ∧ (∫ v, bracket v ^ n * g t v) ≤ M := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,fun t ht htT => ?_⟩
    have hm := (hw t ht htT).mass
    simpa only [pow_zero,one_mul] using
      (show Integrable (g t) ∧ (∫ v, g t v) ≤ 1 from
        ⟨Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero),hm.le⟩)
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨C,hC,hh⟩ := Data.action_estimate hI n
    let J := ∫ v, bracket v ^ (n+1) * g 0 v
    refine ⟨|J|+C*M*T,by positivity,fun t ht htT => ?_⟩
    refine fatou (hw t ht htT).cont (h.nonneg _ ht.le) (n+1) (by positivity) ?_
    intro R hr
    have hR := zero_lt_one.trans_le hr
    let φ := test (n+1) R
    let m := fun s => ∫ v, φ v * g s v
    have hφ := test_smooth (n+1) R
    have hk := test_compact (n+1) hR
    have h₀ : m 0 ≤ |J| := by
      refine le_trans ?_ (le_abs_self J)
      exact integral_mono ((hφ.continuous.mul hi.continuous).integrable_of_hasCompactSupport
        hk.mul_right) (init_int hi (n+1)) fun v =>
          mul_le_mul_of_nonneg_right (test_range _ _ _).2 (hi.nonneg _)
    have hd (s) (h₁ : s ∈ Ioo 0 t) :=
      compact_test h hs h₁.1 (hw s h₁.1 (h₁.2.le.trans htT)) hφ hk
    have hd' : DifferentiableOn ℝ m (Ioo 0 t) := fun s h₁ =>
      (hd s h₁).differentiableAt.differentiableWithinAt
    obtain ⟨s,hs',he⟩ := exists_deriv_eq_slope m ht
      (compact_continuous h hφ.continuous hk) hd'
    have hst := hs'.2.le.trans htT
    have hd₁ : deriv m s = ∫ v, g s v * action (g s) φ (σ s) v := (hd s hs').deriv
    obtain ⟨hint,hb⟩ := hm s hs'.1 hst
    have hbound : deriv m s ≤ C*M := by
      rw [hd₁]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hint.const_mul C) ?_).trans ?_
      · filter_upwards with v
        rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs'.1.le v)]
        exact (mul_le_mul_of_nonneg_left (hh R hr _ (hw s hs'.1 hst) v (σ s)
          (h.factor s hs'.1 v)) (h.nonneg s hs'.1.le v)).trans_eq (by ring)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hb hC.le
    rw [he,sub_zero,div_le_iff₀ ht] at hbound
    change m t ≤ |J| + C*M*T
    linarith only [h₀,hbound,mul_le_mul_of_nonneg_left htT (mul_pos hC hM).le]

end FengWangKac.FiniteCeiling
