import FengWangKac.SharpTailWindow
import FengWangKac.SharpPowerLocal
import FengWangKac.SharpTailComparison

/-!
# Particle scores and dissipation for the power balance

The common score works for the chain rule and the tilted inequalities.
Only finite Fisher information is needed here. Its bound can depend on
the initial tensor and the particle count.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h T : ℝ} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ} {u : ℝ → Velocity → ℝ}

structure PowerScores (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) (l L : ℝ) : Prop where
  input : ∀ T, PowerLocal.Input F A l L T
  spatial : ∀ T, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    HasWeakScore (F t) (A t) ∧ Integrable (dissipationDensity (F t) (A t))
  entropy : WeightedKacEntropyLaw F A

theorem PowerScores.time {A : ℝ → Configuration N → Configuration N}
    (d : PowerScores F A l L) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => dissipation (F t) (A t)) volume 0 T :=
  d.entropy.full.time_integrable 0 T le_rfl hT

theorem scores_of_fisher (hn : 0 < N) (hF : IsWeakKacSolution F)
    (hl : 0 < l) (hL : 0 < L) (he : ∀ t, 0 ≤ t → PowerEnvelope l L (F t))
    (hI : UniformParticleFisher F) :
    ∃ A, PowerScores F A l L := by
  let C := exp (L * N)
  have hC : 0 < C := exp_pos _
  have hb (t) (ht : 0 ≤ t) : ∀ᵐ V ∂volume,
      1 * exp (-L * energy V) ≤ F t V ∧ F t V ≤ C * exp (-l * energy V) := by
    simpa only [C,one_mul,sub_eq_add_neg,exp_add,neg_mul] using (he t ht).bounds
  have hf (t) (ht : 0 ≤ t) := integrable_mul_log_of_energy_envelope hC hl hL zero_lt_one
    (hF.integrable ht) ((he t ht).energy_integrable hl hL hn) (hb t ht)
  obtain ⟨B,hB,A,hA⟩ := hI.score hF
  have hlaw := hF.local_entropy_law hC hl hL zero_lt_one hB hb hA
  obtain ⟨hfin,hp⟩ := hlaw.compact hn hF hC hl hL zero_lt_one hb hf
  have hi := integrable_dissipation_of_compact_weights (fun s hs => hF.nonneg s hs.le)
    hn hf hfin hp
  refine ⟨A,fun T => ⟨hl,hL,hF,fun s hs => he s hs.1,B,hB,?_⟩,fun T => ?_,
    .of_compact hF hn hf hi hp⟩
  · exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hA
  · exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      ((hA.and hi).mono fun _ ht => ⟨ht.1.1,ht.2⟩)

theorem tensor_scores_of_gradient (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖logGradient f v‖ ≤ U * bracket v) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    ∃ A, PowerScores F A (min l 1) (envelopeCost l L) := by
  have hI : UniformParticleFisher F := by
    refine ⟨_,sqrt_nonneg ((∫ V : Configuration N,
      KacFisherPropagation.totalCost (tensorDensity f) V) / N),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tensor_fisher_propagation_of_gradient hl hL hf hc hb hn hF h₀ t (le_of_lt ht)
  exact scores_of_fisher hn hF (lt_min hl zero_lt_one)
    (zero_lt_one.trans (envelopeCost_gt_one l hL))
    (fun _ ht => solution_envelope hl hL hf hc.continuous hn hF h₀ ht) hI

theorem tensor_scores (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f U H) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    ∃ A, PowerScores F A (min l 1) (envelopeCost l L) :=
  tensor_scores_of_gradient hl hL hf hc hb.gradient hn hF h₀

end FengWangKac.Sharp
