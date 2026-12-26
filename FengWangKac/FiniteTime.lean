import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-time entropy bound from the localized estimates

The last step of Section 3 of Feng and Wang, arXiv:2612.05077v1.
The entropy evolution inequality, the defect estimate and the two localization
bounds remain explicit inputs. The constants in the conclusion are independent
of the particle number and the terminal time.
-/

noncomputable section

open MeasureTheory Set Real

namespace FengWangKac

/-- Integral comparison for a nonnegative quantity bounded by the primitive
of an integrable function. No differentiability or continuity of `y` is needed. -/
theorem integral_gronwall {T δ K : ℝ} {y g : ℝ → ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hg : IntervalIntegrable g volume 0 T)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hevol : ∀ t ∈ Icc 0 T, y t ≤ δ + ∫ s in (0 : ℝ)..t, g s)
    (hgrowth : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t ≤ K * y t) :
    y T ≤ δ * exp (K * T) := by
  -- Extend the continuous upper bound by its endpoint values.
  let p (t : ℝ) := min T (max 0 t)
  have hp : Continuous p := continuous_const.min (continuous_const.max continuous_id)
  have hp_mem (t : ℝ) : p t ∈ Icc 0 T :=
    ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  let u (t : ℝ) := δ + ∫ s in (0 : ℝ)..p t, g s
  have hu : Continuous u := by
    have h := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact continuous_const.add (h.comp_continuous hp hp_mem)
  have hueq (t : ℝ) (ht : t ∈ Icc 0 T) : u t = δ + ∫ s in (0 : ℝ)..t, g s := by
    simp only [u, p, max_eq_right ht.1, min_eq_right ht.2]
  have hyu (t : ℝ) (ht : t ∈ Icc 0 T) : y t ≤ u t := by
    rw [hueq t ht]
    exact hevol t ht
  -- A second primitive gives a differentiable majorant.
  let v (t : ℝ) := δ + ∫ s in (0 : ℝ)..t, K * u s
  have hKu : Continuous (fun t => K * u t) := continuous_const.mul hu
  have huv (t : ℝ) (ht : t ∈ Icc 0 T) : u t ≤ v t := by
    have hg' : IntervalIntegrable g volume 0 t := by
      apply hg.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    rw [hueq t ht]
    unfold v
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine add_le_add_left (setIntegral_mono_ae_restrict hg'.1
      (hKu.intervalIntegrable 0 t).1 ?_) _
    have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub hgrowth] with s hs hsg
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact hsg.trans (mul_le_mul_of_nonneg_left (hyu s hs') hK)
  have hv' (t : ℝ) : HasDerivAt v (K * u t) t :=
    (hKu.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add δ
  have hδ : 0 ≤ δ := by
    simpa using (hy 0 ⟨le_rfl, hT⟩).trans (hevol 0 ⟨le_rfl, hT⟩)
  have hnorm : ‖v T‖ ≤ gronwallBound δ K 0 (T - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (f := v) (f' := fun t => K * u t) (a := 0) (b := T)
      (fun t _ => (hv' t).continuousAt.continuousWithinAt)
      (fun t _ => (hv' t).hasDerivWithinAt) ?_ ?_ T ⟨hT, le_rfl⟩
    · simp [v, Real.norm_eq_abs, abs_of_nonneg hδ]
    · intro t ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hu0 := (hy t ht').trans (hyu t ht')
      rw [add_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hu0)]
      exact mul_le_mul_of_nonneg_left ((huv t ht').trans (le_abs_self _)) hK
  rw [sub_zero, gronwallBound_ε0] at hnorm
  exact (hyu T ⟨hT, le_rfl⟩).trans ((huv T ⟨hT, le_rfl⟩).trans
    ((le_abs_self _).trans hnorm))

/-- Velocity cutoff used to reduce the Gaussian truncation error to `1 / N`. -/
def velocityCutoff (c : ℝ) (N : ℕ) := √(log N / c)

theorem velocityCutoff_pos {c : ℝ} {N : ℕ} (hc : 0 < c) (hN : 2 ≤ N) :
    0 < velocityCutoff c N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos hn) hc)

theorem velocityCutoff_tail {c : ℝ} {N : ℕ} (hc : 0 < c) (hN : 2 ≤ N) :
    exp (-c * velocityCutoff c N ^ 2) = 1 / (N : ℝ) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [velocityCutoff, sq_sqrt (div_pos (Real.log_pos hn) hc).le, neg_mul,
    mul_div_cancel₀ _ hc.ne', exp_neg, exp_log (zero_lt_one.trans hn), one_div]

/-- The extra `C` in the growth coefficient absorbs the Gaussian tail after
adding `1 / N` to the entropy. The lower bound on `log N` makes this uniform. -/
theorem velocityCutoff_growth {c C : ℝ} {N : ℕ} (hc : 0 < c) (hC : 0 ≤ C)
    (hN : 2 ≤ N) :
    C * velocityCutoff c N + C ≤ (C / √c + C / √(log 2)) * √(log N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have htwo : 0 < √(log 2) := Real.sqrt_pos.2 (log_pos one_lt_two)
  have hroot := Real.sqrt_le_sqrt (Real.log_le_log zero_lt_two hN')
  rw [velocityCutoff, Real.sqrt_div' _ hc.le, add_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  · calc
      C = C / √(log 2) * √(log 2) := (div_mul_cancel₀ _ htwo.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (div_nonneg hC htwo.le)

/-- The low-energy estimate, with the dissipation cancelled against the defect.
The scalar `V` represents the integral of the defect against the particle law. -/
theorem localized_entropy_bound {N : ℕ} {T c C A : ℝ} {H D V : ℝ → ℝ}
    (hN : 2 ≤ N) (hT : 0 ≤ T) (hc : 0 < c) (hC : 0 ≤ C)
    (hH : ∀ t ∈ Icc 0 T, 0 ≤ H t) (hinit : H 0 ≤ A / N)
    (hint : IntervalIntegrable (fun t => -D t + V t) volume 0 T)
    (hevol : ∀ t ∈ Icc 0 T, H t ≤ H 0 + ∫ s in (0 : ℝ)..t, -D s + V s)
    (hdefect : ∀ R : ℝ, 0 < R → ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      V t ≤ D t + C * R * (H t + 1 / N) + C * exp (-c * R ^ 2)) :
    H T ≤ (A + 1) / N * exp ((C / √c + C / √(log 2)) * T * √(log N)) := by
  let K := C * velocityCutoff c N + C
  have hR := velocityCutoff_pos hc hN
  have hK : 0 ≤ K := add_nonneg (mul_nonneg hC hR.le) hC
  have h₁ : (0 : ℝ) ≤ 1 / N := by positivity
  have hδ := add_nonneg (hH 0 ⟨le_rfl, hT⟩) h₁
  calc
    H T ≤ H T + 1 / N := le_add_of_nonneg_right h₁
    _ ≤ (H 0 + 1 / N) * exp (K * T) := by
      refine integral_gronwall (y := fun t => H t + 1 / N) hT hK hint
        (fun t ht => add_nonneg (hH t ht) h₁) ?_ ?_
      · intro t ht
        linarith only [hevol t ht]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, hdefect _ hR] with t hmem h
        have ht : t ∈ Icc 0 T := Ioc_subset_Icc_self hmem
        rw [velocityCutoff_tail hc hN] at h
        dsimp [K]
        linarith only [h, mul_nonneg hC (hH t ht)]
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (exp_pos _).le ?_
      · rw [add_div]
        exact add_le_add_right hinit _
      · apply exp_le_exp.mpr
        rw [mul_right_comm _ T]
        exact mul_le_mul_of_nonneg_right (velocityCutoff_growth hc hC hN) hT
      · rw [add_div]
        exact hδ.trans (add_le_add_right hinit _)

/-- A single constant for the prefactor and the exponent. Here `A, a` are
localization constants and `C, c` are defect constants. -/
def finiteTimeConstant (A a C c : ℝ) :=
  max (A + 1 + A / a) (C / √c + C / √(log 2))

theorem finiteTimeConstant_pos {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (C c : ℝ) :
    0 < finiteTimeConstant A a C c := by
  exact lt_of_lt_of_le (by positivity : 0 < A + 1 + A / a) (le_max_left _ _)

/-- Transfer the low-energy rate to the full law. The inputs correspond to
the two localization estimates, weak entropy evolution and the defect bound.
This reduction applies for `N ≥ 2` because the cutoff must be positive. -/
theorem finite_time_entropy_bound {N : ℕ} {T A a C c : ℝ} {H L D V : ℝ → ℝ}
    (hN : 2 ≤ N) (hT : 0 ≤ T) (hA : 0 ≤ A) (ha : 0 < a) (hC : 0 ≤ C) (hc : 0 < c)
    (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t)
    (hinit : L 0 ≤ A / N * exp (-a * N))
    (htransfer : H T ≤ L T + A * exp (-a * N))
    (hint : IntervalIntegrable (fun t => -D t + V t) volume 0 T)
    (hevol : ∀ t ∈ Icc 0 T, L t ≤ L 0 + ∫ s in (0 : ℝ)..t, -D s + V s)
    (hdefect : ∀ R : ℝ, 0 < R → ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      V t ≤ D t + C * R * (L t + 1 / N) + C * exp (-c * R ^ 2)) :
    H T ≤ finiteTimeConstant A a C c / N *
      exp (finiteTimeConstant A a C c * T * √(log N)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_two.trans_le hN)
  have hinit' : L 0 ≤ A / N := hinit.trans
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hn.le)))
  have hlocal := localized_entropy_bound hN hT hc hC hL hinit' hint hevol hdefect
  have htail : A * exp (-a * N) ≤ A / a / N := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left hA (mul_pos ha hn)
      (by linarith only [add_one_le_exp (a * N)])
  let B := finiteTimeConstant A a C c
  have hB : 0 < B := finiteTimeConstant_pos hA ha C c
  let E := exp (B * T * √(log N))
  have hE : 1 ≤ E := one_le_exp (by positivity)
  have hlow : L T ≤ (A + 1) / N * E := by
    apply hlocal.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT) (sqrt_nonneg _))
  calc
    H T ≤ L T + A * exp (-a * N) := htransfer
    _ ≤ (A + 1) / N * E + A / a / N * E :=
      add_le_add hlow (htail.trans (le_mul_of_one_le_right (by positivity) hE))
    _ = (A + 1 + A / a) / N * E := by rw [← add_mul, ← add_div]
    _ ≤ B / N * E := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hn.le) (exp_pos _).le

end FengWangKac
