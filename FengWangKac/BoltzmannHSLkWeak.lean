import FengWangKac.BoltzmannHSLkPair

/-! # Weak cutoff testing under a general polynomial bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


variable {ψ : Velocity → ℝ}

private theorem cap_estimate (hp : ∀ v, ‖ψ v‖ ≤ power n v) (j : ℕ) (v : Velocity) :
    ‖capTest ψ j v‖ ≤ power n v := by
  unfold capTest
  split_ifs
  · exact hp _
  rw [norm_zero]
  exact power_nonneg n _

private theorem cap_price (hf : PositiveDensity f)
    (hp : ∀ v, ‖ψ v‖ ≤ power n v) (j : ℕ) (x : Event) :
    ‖product f f (before x) * collisionChange (capTest ψ j) x‖ ≤
      4 * product (Relaxation.weight (2*n) f) (Relaxation.weight (2*n) f) (before x) := by
  have he : pairSize (after x) = pairSize (before x) := by
    rw [pairSize,pairSize,after,before,energy_outgoing]
  have h (p : Pair) (v : Velocity) (hv : linearEnergy v ≤ pairSize p) :
      ‖capTest ψ j v‖ ≤ pairSize p^n :=
    (cap_estimate hp j v).trans
      ((power_eq n _).trans_le (pow_le_pow_left₀ (linearEnergy_pos _).le hv n))
  have hl (p : Pair) := h p _ (pairSize_left p)
  have hr (p : Pair) := h p _ (pairSize_right p)
  have ha := hl (after x)
  have hb := hr (after x)
  rw [he] at ha hb
  have ht : ‖collisionChange (capTest ψ j) x‖ ≤ 4 * pairSize (before x) ^ n := by
    refine (norm_sub_le _ _).trans ?_
    exact le_trans (add_le_add (norm_sub_le _ _) le_rfl)
      (le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
        (by linarith only [ha,hb,hl (before x),hr (before x)]))
  rw [norm_mul,Real.norm_of_nonneg (product_pos hf _).le]
  have hq : 0 ≤ pairSize (before x) :=
    (linearEnergy_pos _).le.trans (pairSize_left _)
  have hm := pow_le_pow_left₀ hq (pairSize_mul (before x).1 (before x).2) n
  rw [mul_pow,← power_eq,← power_eq] at hm
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) (product_pos hf _).le).trans_eq ?_
  unfold product Relaxation.weight power
  ring

theorem polynomial_weak (hn : 0 < n) (hf : LogSlice f c C a A L)
    (hm : Measurable ψ) (hp : ∀ v, ‖ψ v‖ ≤ power n v)
    (he : GoodCut b ε) (hγ : VerySoft γ) :
    let W := cutoff b γ ε
    Integrable (fun x => product f f (before x) * collisionChange ψ x) W.law ∧
    (∫ v, ψ v * Q W f f v) =
      (1/2:ℝ) * ∫ x, product f f (before x) * collisionChange ψ x ∂W.law := by
  let W := cutoff b γ ε
  have hw := (he.part hγ).bounded
  have hj (j : ℕ) : Measurable (capTest ψ j) :=
    Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const
  have hc (j : ℕ) := Q_weak hw hf.density.integrable (hj j) (capTest_bound ψ j)
  have hq := Q_integrable hw hf.density.integrable hf.density.integrable
  have hi := power_bell n (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hu : Tendsto (fun j => ∫ v, capTest ψ j v * Q W f f v) atTop
      (𝓝 (∫ v, ψ v * Q W f f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j =>
      (hj j).aestronglyMeasurable.mul hq.aestronglyMeasurable)
      hi (fun j => ae_of_all _ fun v =>
        (norm_mul _ _).trans_le (mul_le_mul (cap_estimate hp j v) (cut_majorant hf he hγ v)
          (norm_nonneg _) (power_nonneg n v))) ?_
    filter_upwards with v
    exact tendsto_const_nhds.congr' ((capTest_eventually ψ v).mono fun _ hk =>
      congrArg (fun y => y * Q W f f v) hk.symm)
  have hd := weight_int hf (by omega : 0 < 2*n)
  have hb : Integrable (fun x => 4 * product (Relaxation.weight (2*n) f) (Relaxation.weight (2*n) f)
      (before x)) W.law := (hw.source (hd.mul_prod hd)).const_mul _
  let F := fun j x => product f f (before x) * collisionChange (capTest ψ j) x
  let G := fun x => product f f (before x) * collisionChange ψ x
  have hF (j : ℕ) : AEStronglyMeasurable (F j) W.law := (hc j).1.aestronglyMeasurable
  have ht : ∀ᵐ x ∂W.law, Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((capChange_eventually ψ x).mono fun _ hk =>
      congrArg (fun y => product f f (before x)*y) hk.symm)
  have hv := tendsto_integral_of_dominated_convergence _ hF hb
    (fun j => ae_of_all _ (cap_price hf.density hp j)) ht
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hF ht)
    (ae_of_all _ fun x => ?_),tendsto_nhds_unique hu ?_⟩
  · obtain ⟨j,hj'⟩ := (capChange_eventually ψ x).exists
    rw [← hj']
    exact cap_price hf.density hp j x
  exact (hv.const_mul (1/2:ℝ)).congr' (Eventually.of_forall fun j => (hc j).2.symm)

end Continuation.Uniform
end FengWangKac.Boltzmann
