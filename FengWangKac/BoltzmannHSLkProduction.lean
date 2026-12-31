import FengWangKac.BoltzmannHSLkWeak

/-! # Removing cutoffs in the signed time-weighted moment estimate -/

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


theorem test_norm (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    ‖test n s v‖ ≤ power (n + 6) v :=
  (Real.norm_of_nonneg (test_pos hs n v).le).trans_le (test_le hs n v)

theorem test_cut_limit (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 ≤ s) (n : ℕ) :
    Tendsto (fun ε => ∫ v, test n s v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, test n s v * softQ b γ f v)) := by
  have hi := power_bell (n + 6) (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_good_cut hb] with ε he
    exact (test_meas n s).aestronglyMeasurable.mul
      (Q_integrable (he.part hγ).bounded hf.density.integrable hf.density.integrable).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb] with ε he
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul (test_norm hs n v) (cut_majorant hf he hγ v)
      (norm_nonneg _) (power_nonneg _ _)
  exact ae_of_all _ fun v => (Packets.cutoff_Q_limit hf hb hγ v).const_mul _

theorem cut_integral (hf : LogSlice f c C a A L) (he : GoodCut b ε)
    (hγ : VerySoft γ) (hs : 0 ≤ s) (hη : 0 < η) (hK : 1 ≤ K)
    (hq : ∀ r ≥ 0, 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K)
    (hi : Integrable (majorant n s α η (K + 1) f b) events) :
    4 * (∫ v, test n s v * Q (cutoff b γ ε) f f v) ≤
      ∫ x in portion b γ ε, majorant n s α η (K + 1) f b x ∂events := by
  obtain ⟨hj,hp⟩ := polynomial_weak (by omega : 0 < n + 6) hf
    (test_meas n s) (test_norm hs n) he hγ
  have hh : Integrable (priced n s (cutoff b γ ε) f) events :=
    (cutoff b γ ε).pair.law_integrable.mp hj
  have hm := (Relaxation.cover he.folded γ).measurableSet ε
  have hp' : (∫ v, test n s v * Q (cutoff b γ ε) f f v) =
      (1/2:ℝ) * ∫ x, priced n s (cutoff b γ ε) f x ∂events :=
    hp.trans (congrArg ((1/2:ℝ) * ·) ((cutoff b γ ε).pair.law_integral _))
  rw [← integral_indicator hm, hp',
    ← mul_assoc, show (4 : ℝ) * (1/2) = 2 by norm_num]
  exact reflection hh (hi.indicator hm) (portion_bound hf.density hγ hs hη hK hq he)

/-- The negative term will absorb the derivative of the time weight. -/
theorem production (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (hα : VerySoft α) (hB : Expected volume (fun w => f w ^ 3) B)
    (hM : moment 2 f ≤ M) (hη : 0 < η) (hK : 1 ≤ K)
    (hsmall : 2 * η * (M + radialCost α B) ≤ 1 / 200)
    (hq : ∀ r ≥ 0, 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K) :
    (∫ v, test n s v * softQ b γ f v) ≤
      b.betaTwo / 2 * (residual n (K + 1) η / (1 + s) ^ 2 * M - dissipation n s f / 200) := by
  have hm := majorant_mean hf hs hα hB hM hη
    (show 0 < K + 1 by linarith) hsmall n b
  have hi := (Relaxation.cover hb γ).integral_tendsto_of_countably_generated hm.integrable
  have hh := le_of_tendsto_of_tendsto ((test_cut_limit hf hb hγ hs n).const_mul 4) hi
    ((eventually_good_cut hb).mono fun _ h => cut_integral hf h hγ hs hη hK hq hm.integrable)
  linarith only [hh.trans hm.le]

end Continuation.Uniform
end FengWangKac.Boltzmann
