import FengWangKac.BoltzmannDecayMass
import FengWangKac.BoltzmannImpactChange

/-! # Absolute integrability of the reflected impact observable -/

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

def impact (f : Velocity → ℝ) (v : Velocity) (p : Impact) :=
  mirrorSum (product f f) (v,p.1) p.2

def fixFirst (v : Velocity) (p : Impact) : Event := ((v,p.1),p.2)

theorem fixFirst_meas (v : Velocity) : Measurable (fixFirst v) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem mirror_event_meas (hf : Measurable F) :
    Measurable (Function.uncurry (mirrorSum F)) := by
  have ho := hf.comp continuous_outgoing.measurable
  have hi : Measurable (fun z : Event => F z.1) := hf.comp measurable_fst
  exact (ho.sub hi).add ((ho.comp (measurable_fst.prodMk measurable_mirror_axis)).sub hi)

theorem impact_meas (hf : Continuous f) (v : Velocity) : Measurable (impact f v) := by
  have hp : Continuous (product f f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have he := (mirror_event_meas (F := product f f) hp.measurable).comp (fixFirst_meas v)
  simpa only [impact,Function.comp_def,Function.uncurry_apply_pair,fixFirst] using he

theorem Second.flux_average (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    (∫ σ, ‖flux W f g p σ‖ ∂surface) ≤
      (L*M * tail k p.1 * (10*b.betaTwo)) * radial k γ p.1 p.2 := by
  have hn : 0 ≤ L*M * tail k p.1 * b.betaTwo :=
    mul_nonneg (mul_nonneg (mul_nonneg hf.nonneg hg.nonneg)
      (tail_pos _ _).le) b.second_pos.le
  have hh := integral_mono (hf.flux_int hg hb hw p).norm
    ((b.second_integrable (incoming p)).const_mul _) (hf.angular hg hb hw p)
  rw [integral_const_mul,b.second_integral] at hh
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cost_radial hγ k p) hn]

theorem Second.impact_int (hf : Second (2*k) f L) (hb : b.Folded) (hγ : VerySoft γ)
    (hk : 4 ≤ k) (v : Velocity) :
    Integrable (fun p => partnerRate b γ v p * impact f v p) (volume.prod surface) := by
  have hm := ((measurable_partnerRate b γ v).mul (impact_meas hf.continuous v))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun w => hf.flux_int hf hb (fun _ => le_rfl) (v,w),?_⟩
  refine ((radial_int hk hγ v).integrable.const_mul (L*L*tail k v*(10*b.betaTwo))).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hf.flux_average hf hb hγ (fun _ => le_rfl) (v,w)

end Decay

end FengWangKac.Boltzmann
