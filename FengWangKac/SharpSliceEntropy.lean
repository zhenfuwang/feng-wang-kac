import FengWangKac.SharpPairScalar
import FengWangKac.Superadditivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lower semicontinuity of the finite entropy bound

Along an almost everywhere convergent subsequence we truncate the
nonnegative relative entropy integrand by its integrable limit. This
argument also handles vanishing values of the numerator.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp

variable {n k : ℕ} {t T K B : ℝ} {F G X Y : Configuration n → ℝ}
open Pair

theorem l1_subsequence {U : ℕ → Configuration n → ℝ}
    (hU : ∀ i, Integrable (U i)) (hF : Integrable F)
    (ht : Tendsto (fun i => ∫ V, |U i V - F V|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ V ∂volume, Tendsto (fun i => U (φ i) V) atTop (𝓝 (F V)) := by
  have hw : TendstoInMeasure volume U atTop F := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun i => (hU i).aestronglyMeasurable) hF.aestronglyMeasurable ?_
    have he (i : ℕ) : eLpNorm (U i - F) 1 volume =
        ENNReal.ofReal (∫ V, |U i V - F V|) := by
      rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
        ((hU i).sub hF)]
      simp only [Real.norm_eq_abs,Pi.sub_apply]
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  exact hw.exists_seq_tendsto_ae'

theorem lambda_integral (h : EntropyPair F G) :
    Integrable (fun V => Λ (F V) (G V)) ∧
      (∫ V, Λ (F V) (G V)) = totalEntropy F G := by
  have hi := h.integrable.sub h.integrable_left
  refine ⟨hi.add h.integrable_right,?_⟩
  change (∫ V, (entropyDensity F G - F) V + G V) = _
  rw [integral_add hi h.integrable_right,integral_sub' h.integrable h.integrable_left,
    h.mass,h.reference_mass,sub_add_cancel]
  rfl

theorem lambda_tendsto {a b : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (hy : 0 < y)
    (hb' : ∀ i, 0 < b i) :
    Tendsto (fun i => Λ (a i) (b i)) atTop (𝓝 (Λ x y)) := by
  simp_rw [lambda_scale _ (hb' _),lambda_scale _ hy]
  have hc : Continuous entropyRemainder :=
    (continuous_mul_log.sub continuous_id).add continuous_const
  exact hb.mul ((hc.tendsto _).comp (ha.div hb hy.ne'))

theorem entropy_limit_bound {U W : ℕ → Configuration n → ℝ}
    (h : EntropyPair F G) (hi : ∀ i, EntropyPair (U i) (W i))
    (hu : Tendsto (fun i => ∫ V, |U i V - F V|) atTop (𝓝 0))
    (hw : ∀ V, Tendsto (fun i => W i V) atTop (𝓝 (G V)))
    (hb : ∀ i, totalEntropy (U i) (W i) ≤ B) : totalEntropy F G ≤ B := by
  obtain ⟨φ,hφ,he⟩ := l1_subsequence (fun i => (hi i).integrable_left) h.integrable_left hu
  let A := fun V => Λ (F V) (G V)
  let C := fun i V => Λ (U (φ i) V) (W (φ i) V)
  let Z := fun i V => min (C i V) (A V)
  obtain ⟨hA,hA'⟩ := lambda_integral h
  have hC (i) : Integrable (C i) := (lambda_integral (hi _)).1
  have hZ (i) : Integrable (Z i) := (hC i).inf hA
  have ht : Tendsto (fun i => ∫ V, Z i V) atTop (𝓝 (∫ V, A V)) := by
    refine tendsto_integral_of_dominated_convergence A
      (fun i => (hZ i).aestronglyMeasurable) hA ?_ ?_
    · intro i
      filter_upwards [h.nonneg,h.pos,(hi (φ i)).nonneg,(hi (φ i)).pos] with V hf hg hu hw
      have hn : 0 ≤ Z i V := le_min (lambda_pos_ref hu hw) (lambda_pos_ref hf hg)
      rw [Real.norm_of_nonneg hn]
      exact min_le_right _ _
    · filter_upwards [he,h.pos,ae_all_iff.mpr (fun i => (hi i).pos)] with V hv hg hp
      have hc : Tendsto (fun i => C i V) atTop (𝓝 (A V)) :=
        lambda_tendsto hv ((hw V).comp hφ) hg (fun i => hp (φ i))
      simpa only [min_self] using hc.min (tendsto_const_nhds (x := A V))
  rw [← hA']
  exact le_of_tendsto' ht fun i => (integral_mono (hZ i) (hC i)
    (fun V => min_le_left _ _)).trans ((lambda_integral (hi _)).2.le.trans (hb _))

end FengWangKac.Sharp
