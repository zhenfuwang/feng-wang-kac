import FengWangKac.BoltzmannDecayTaylor

/-! # Removing both cutoffs in the signed density equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff_paired (he : GoodCut b s) (hγ : VerySoft γ) (hf : Continuous f)
    (hg : Continuous g) (p : Pair) :
    paired (cutoff b γ s) f g p =
      (cutoff b γ s).pair.generator (product f g) p := by
  have hp : Continuous (product f g) := (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hw := he.part hγ
  exact (pair_mirror_identity hw.axial (hw.bounded.integrable p) hp).symm

theorem cutoff_collision (he : GoodCut b s) (hγ : VerySoft γ) (hf : Continuous f)
    (hg : Continuous g) :
    collision (cutoff b γ s) f g = Q (cutoff b γ s) f g := by
  funext v
  rw [collision,Q]
  simp_rw [cutoff_paired he hγ hf hg]

theorem Second.paired_limit (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (γ : ℝ) (p : Pair) :
    Tendsto (fun s => paired (cutoff b γ s) f g p) (𝓝[>] (0:ℝ))
      (𝓝 (paired (full b γ) f g p)) := by
  unfold paired
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((b.second_integrable (incoming p)).const_mul
      (L*M * (tail k p.1 * tail k p.2) * cost p * speed p^γ)) ?_
  · exact Eventually.of_forall fun s =>
      (hf.flux_int hg hb (cutoff_le b γ s) p).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ (hf.angular hg hb (cutoff_le b γ s) p)
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_full hb γ (p,σ)] with s hs
  rw [flux,flux,hs]

theorem Second.collision_limit (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) (v : Velocity) :
    Tendsto (fun s => collision (cutoff b γ s) f g v) (𝓝[>] (0:ℝ))
      (𝓝 (collision (full b γ) f g v)) := by
  unfold collision
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((radial_int hk hγ v).integrable.const_mul (L*M*tail k v*(10*b.betaTwo))) ?_
  · exact Eventually.of_forall fun s =>
      (hf.paired_int hg hb hγ (cutoff_le b γ s) hk v).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun w =>
      hf.paired_bound hg hb hγ (cutoff_le b γ s) (v,w)
  exact ae_of_all _ fun w => hf.paired_limit hg hb γ (v,w)

end Decay

end FengWangKac.Boltzmann
