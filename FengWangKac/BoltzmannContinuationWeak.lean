import FengWangKac.BoltzmannContinuationChange

/-! # Weak identity for polynomial energy moments at fixed cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem power_weak (hn : 0 < n) (hf : LogSlice f c C a A L)
    (he : GoodCut b ε) (hγ : VerySoft γ) :
    let W := cutoff b γ ε
    Integrable (fun x => product f f (before x) * collisionChange (power n) x) W.law ∧
    (∫ v, power n v * Q W f f v) =
      (1/2:ℝ) * ∫ x, product f f (before x) * collisionChange (power n) x ∂W.law := by
  let W := cutoff b γ ε
  have hw := (he.part hγ).bounded
  have hc (j : ℕ) := Q_weak hw hf.density.integrable (cap_power n j) (capTest_bound (power n) j)
  have hq := Q_integrable hw hf.density.integrable hf.density.integrable
  have hi := power_bell n (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hu : Tendsto (fun j => ∫ v, capTest (power n) j v * Q W f f v) atTop
      (𝓝 (∫ v, power n v * Q W f f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j =>
      (cap_power n j).aestronglyMeasurable.mul hq.aestronglyMeasurable)
      hi (fun j => ae_of_all _ fun v =>
        (norm_mul _ _).trans_le (mul_le_mul (cap_le n j v) (cut_majorant hf he hγ v)
          (norm_nonneg _) (power_nonneg n v))) ?_
    filter_upwards with v
    exact tendsto_const_nhds.congr' ((capTest_eventually (power n) v).mono fun _ hj =>
      congrArg (fun y => y * Q W f f v) hj.symm)
  have hd := weight_int hf (by omega : 0 < 2*n)
  have hb : Integrable (fun x => 4 * product (Relaxation.weight (2*n) f) (Relaxation.weight (2*n) f)
      (before x)) W.law := (hw.source (hd.mul_prod hd)).const_mul _
  let F := fun j x => product f f (before x) * collisionChange (capTest (power n) j) x
  let G := fun x => product f f (before x) * collisionChange (power n) x
  have hm (j : ℕ) : AEStronglyMeasurable (F j) W.law := (hc j).1.aestronglyMeasurable
  have ht : ∀ᵐ x ∂W.law, Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((capChange_eventually (power n) x).mono fun _ hj =>
      congrArg (fun y => product f f (before x)*y) hj.symm)
  have hv := tendsto_integral_of_dominated_convergence _ hm hb
    (fun j => ae_of_all _ (cap_weight n hf.density j)) ht
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
    (ae_of_all _ fun x => ?_),tendsto_nhds_unique hu ?_⟩
  · obtain ⟨j,hj⟩ := (capChange_eventually (power n) x).exists
    rw [← hj]
    exact cap_weight n hf.density j x
  exact (hv.const_mul (1/2:ℝ)).congr' (Eventually.of_forall fun j => (hc j).2.symm)

end Continuation

end FengWangKac.Boltzmann
