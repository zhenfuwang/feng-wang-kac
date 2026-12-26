import FengWangKac.Localization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A concrete cutoff for Definition 3.1

The Gaussian estimate gives a positive lower bound on the retained mass.
The complement has positive mass because a positive tensor density assigns
positive probability to the open set of configurations above the threshold.
-/

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {L : ℝ}

def smoothCutoff (L r : ℝ) : ℝ := smoothTransition (energyThreshold L - r)

theorem smoothCutoff_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothCutoff L) :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem smoothCutoff_measurable (L : ℝ) : Measurable (smoothCutoff L) :=
  (smoothCutoff_smooth L).continuous.measurable

theorem smoothCutoff_range (L r : ℝ) (_ : 0 ≤ r) :
    smoothCutoff L r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem smoothCutoff_one (L r : ℝ) (_ : 0 ≤ r) (hr : r ≤ energyThreshold L - 1) :
    smoothCutoff L r = 1 := smoothTransition.one_of_one_le (by linarith)

theorem smoothCutoff_zero (L r : ℝ) (hr : energyThreshold L ≤ r) :
    smoothCutoff L r = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)

theorem smoothCutoff_support (hN : 0 < N) (F : Configuration N → ℝ) (p : ℝ) :
    Function.support (localizedDensity (energyCutoff (smoothCutoff L)) F p) ⊆
      lowEnergy (energyThreshold L) N := by
  intro V h
  by_contra hV
  apply h
  simp only [localizedDensity, energyCutoff_eq_zero hN (smoothCutoff_zero L) hV,
    zero_mul, zero_div]

theorem energyCutoff_smooth (L : ℝ) :
    ContDiff ℝ ∞ (energyCutoff (N := N) (smoothCutoff L)) := by
  have he : ContDiff ℝ ∞ (energy (N := N)) := by
    simp only [funext (energy_eq (N := N))]
    exact contDiff_const.add (ContDiff.sum fun i _ => ContDiff.norm_sq (𝕜 := ℝ) (contDiff_apply ℝ Velocity i))
  exact (smoothCutoff_smooth L).comp (he.div_const _)

theorem cutoffMass_pos_of_gaussian (hN : 0 < N) (hL : 0 < L)
    {f : Velocity → ℝ} (hf : ∀ v, 0 ≤ f v) (hm : (∫ v, f v) = 1)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    0 < cutoffMass (smoothCutoff L) (tensorDensity (N := N) f) := by
  have ht := cutoffMass_tail_of_gaussian hN hL hf hm hg (smoothCutoff_measurable L)
    (smoothCutoff_range L) (smoothCutoff_one L)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  linarith [exp_lt_one_iff.mpr (by linarith : -2 * (N : ℝ) < 0)]

private theorem high_energy_open_nonempty (hN : 0 < N) (K : ℝ) :
    Set.Nonempty {V : Configuration N | K * N < energy V} := by
  obtain ⟨v, hv⟩ := exists_norm_eq Velocity (abs_nonneg K)
  refine ⟨fun _ => v, ?_⟩
  change K * N < energy (fun _ : Fin N => v)
  simp only [energy_eq, hv, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : K < 1 + K ^ 2 := by nlinarith [sq_nonneg (K - 1 / 2)]
  linarith [mul_lt_mul_of_pos_left hx hn]

theorem discardedMass_pos (hN : 0 < N) {F : Configuration N → ℝ}
    (hf : ∀ V, 0 < F V) (hm : (∫ V, F V) = 1) (L : ℝ) :
    0 < 1 - cutoffMass (smoothCutoff L) F := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he := (energyCutoff_mass hN (ae_of_all _ fun V => (hf V).le) hi hm
    (smoothCutoff_measurable L) (smoothCutoff_range L) (smoothCutoff_one L)).1
  unfold cutoffMass
  rw [← he]
  let g (V : Configuration N) := (1 - energyCutoff (smoothCutoff L) V) * F V
  have hχ (V : Configuration N) : energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
    smoothCutoff_range _ _ (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V))
      (Nat.cast_nonneg _))
  have hg (V : Configuration N) : 0 ≤ g V :=
    mul_nonneg (sub_nonneg.mpr (hχ V).2) (hf V).le
  have ig : Integrable g := by
    have hc := (energyCutoff_smooth (N := N) L).continuous.measurable
    refine hi.mono' ((measurable_const.sub hc).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (ae_of_all _ fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg V)]
    exact mul_le_of_le_one_left (hf V).le (sub_le_self _ (hχ V).1)
  apply (integral_pos_iff_support_of_nonneg hg ig).2
  have ho : IsOpen {V : Configuration N | energyThreshold L * N < energy V} :=
    isOpen_lt continuous_const continuous_energy
  refine lt_of_lt_of_le (ho.measure_pos volume (high_energy_open_nonempty hN _))
    (measure_mono ?_)
  intro V hV
  have hv : V ∉ lowEnergy (energyThreshold L) N := by
    change ¬energy V ≤ energyThreshold L * N
    exact not_le.mpr hV
  change g V ≠ 0
  simpa only [g, energyCutoff_eq_zero hN (smoothCutoff_zero L) hv, sub_zero,
    one_mul] using (hf V).ne'

end FengWangKac
