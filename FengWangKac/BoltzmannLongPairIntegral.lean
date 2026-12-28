import FengWangKac.BoltzmannLongPairBound

/-! # Absolute integrability of the pre-post weak collision difference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem angular_envelope (ha : 0 < a) (b : Angular) (K : ℝ) :
    Integrable (fun x : Event => K * pairBell a x.1 *
      secondWeight b (dot (incoming x.1) x.2)) events := by
  have hp : Continuous (pairBell a) := Real.continuous_exp.comp (continuous_const.mul continuous_energy)
  have hs : Measurable (secondWeight b) :=
    (measurable_const.sub (measurable_id.pow_const (2:ℕ))).mul b.measurable
  refine (integrable_prod_iff ((measurable_const.mul (hp.measurable.comp measurable_fst)).mul
    (hs.comp measurable_cosine)).aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun p => (b.second_integrable (incoming p)).const_mul (K * pairBell a p),?_⟩
  change Integrable (fun p => ∫ σ, ‖K * pairBell a p * secondWeight b (dot (incoming p) σ)‖ ∂surface)
  simp_rw [norm_mul,Real.norm_of_nonneg (b.second_nonneg _ _),integral_const_mul,b.second_integral]
  exact (((pairBell_integrable ha).norm).const_mul ‖K‖).mul_const _

theorem signed_measurable (hf : Continuous f) (hψ : Continuous ψ) :
    Measurable (signedChange f ψ) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hb : Measurable before := measurable_fst
  have h : Measurable (product f f) := (hf.measurable.comp measurable_fst).mul
    (hf.measurable.comp measurable_snd)
  exact ((h.comp ha).sub (h.comp hb)).mul
    ((((hψ.measurable.comp ha.fst).add (hψ.measurable.comp ha.snd)).sub
      (hψ.measurable.comp hb.fst)).sub (hψ.measurable.comp hb.snd))

theorem signed_integrable (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hB : Curvature ψ B) :
    Integrable (signedChange f ψ) (full b γ).law := by
  apply (full b γ).pair.law_integrable.mpr
  have hi := angular_envelope (half_pos (half_pos hf.bounds.decay)) b (pairedCost B L C a)
  exact hi.mono' ((full b γ).measurable.mul
    (signed_measurable hf.continuous hd.continuous)).aestronglyMeasurable
    (ae_of_all _ fun x => paired_bound hf hb hγ hd hB x.1 x.2)

theorem flip_signed (f ψ : Velocity → ℝ) (x : Event) :
    signedChange f ψ (flipDirection x) = signedChange f ψ x := by
  have he : after (flipDirection x) = (after x).swap := outgoing_flip _ _
  have hh (p : Pair) : product f f p.swap = product f f p := mul_comm _ _
  rw [signedChange,signedChange,collisionChange,collisionChange,he,hh,Prod.fst_swap,Prod.snd_swap,
    add_comm (ψ (after x).2)]
  rfl

end LongTime

end FengWangKac.Boltzmann
