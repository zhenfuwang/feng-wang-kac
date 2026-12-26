import FengWangKac.SharpFirstScalar
import FengWangKac.SharpCommon
import FengWangKac.SharpSmoothTransfer

/-!
# Comparing the shifted entropy with the entropy of the first label

Use unnormalized entropy. The proof is invariant under a change of the
velocity representative on a null set.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : Configuration n → ℝ} {f g : Velocity → ℝ}

def entropy (g f : Velocity → ℝ) := ∫ v, value (g v) (f v)

theorem remainder (hn : 1 ≤ n) (hp : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) (hg : g =ᵐ[volume] oneVelocity hn P) :
    Integrable (fun v => f v * entropyRemainder (g v / f v)) ∧
      (∫ v, f v * entropyRemainder (g v / f v)) = firstEntropy hn P f := by
  let W := remainderDensity (marginalDensity hn P) (tensorDensity f)
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  obtain ⟨hi,hm⟩ := integrate_remainder (hp.marginal hf hn)
  have hw : (fun v => f v * entropyRemainder (g v / f v)) =ᵐ[volume]
      W ∘ (MeasurableEquiv.funUnique (Fin 1) Velocity).symm := by
    filter_upwards [hg] with v hv
    rw [hv]
    simp [W,oneVelocity,remainderDensity,tensorDensity,MeasurableEquiv.funUnique]
    exact Or.inl rfl
  exact ⟨((he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi).congr hw.symm,
    (integral_congr_ae hw).trans ((he.integral_comp' W).trans hm)⟩

theorem compare (hn : 1 ≤ n) (hp : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) (hg : g =ᵐ[volume] oneVelocity hn P) :
    Integrable (fun v => value (g v) (f v)) ∧
    0 ≤ entropy g f ∧ entropy g f ≤ firstEntropy hn P f ∧
      firstEntropy hn P f ≤ 25 * entropy g f := by
  obtain ⟨hi,he⟩ := remainder hn hp hf hg
  obtain ⟨ig,ng,_⟩ := oneVelocity_data hn hp hf
  have hm := (ig.congr hg.symm).aemeasurable
  have hu := hf.integrable.aemeasurable
  have hv : AEMeasurable (fun v => value (g v) (f v)) volume := by
    have h := hm.div hu
    exact hu.mul (((aemeasurable_const.add h).mul
      ((aemeasurable_const.add h).div aemeasurable_const).log).sub (h.sub aemeasurable_const))
  have hn' : ∀ᵐ v ∂volume, 0 ≤ g v := by
    filter_upwards [hg,ng] with v hv hn
    rwa [hv]
  have hval : Integrable (fun v => value (g v) (f v)) := by
    refine hi.mono' hv.aestronglyMeasurable ?_
    filter_upwards [hn'] with v hx
    rw [Real.norm_of_nonneg (value_bounds hx (hf.pos v)).1]
    exact (value_bounds hx (hf.pos v)).2.1
  unfold entropy
  rw [← he,← integral_const_mul]
  refine ⟨hval,integral_nonneg_of_ae ?_,integral_mono_ae hval hi ?_,
    integral_mono_ae hi (hval.const_mul _) ?_⟩
  · filter_upwards [hn'] with v hx using (value_bounds hx (hf.pos v)).1
  · filter_upwards [hn'] with v hx using (value_bounds hx (hf.pos v)).2.1
  · filter_upwards [hn'] with v hx using (value_bounds hx (hf.pos v)).2.2.1

end FengWangKac.Sharp.First
