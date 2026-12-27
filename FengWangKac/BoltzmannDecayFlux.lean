import FengWangKac.BoltzmannDecayRadial

/-! # The reflected bilinear collision operator -/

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

def flux (W : Rate) (f g : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  W (p,σ) * mirrorSum (product f g) p σ

def paired (W : Rate) (f g : Velocity → ℝ) (p : Pair) :=
  (1/2:ℝ) * ∫ σ, flux W f g p σ ∂surface

def collision (W : Rate) (f g : Velocity → ℝ) (v : Velocity) :=
  ∫ w, paired W f g (v,w)

theorem flux_meas (W : Rate) (hf : Measurable f) (hg : Measurable g) :
    Measurable (Function.uncurry (flux W f g)) := by
  have hm : Measurable (product f g) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have ho := hm.comp continuous_outgoing.measurable
  have hi : Measurable (fun z : Event => product f g z.1) := hm.comp measurable_fst
  exact W.measurable.mul ((ho.sub hi).add
    ((ho.comp (measurable_fst.prodMk measurable_mirror_axis)).sub hi))

theorem paired_meas (W : Rate) (hf : Measurable f) (hg : Measurable g) :
    Measurable (paired W f g) :=
  measurable_const.mul (flux_meas W hf hg).stronglyMeasurable.integral_prod_right'.measurable

theorem collision_meas (W : Rate) (hf : Measurable f) (hg : Measurable g) :
    Measurable (collision W f g) :=
  (paired_meas W hf hg).stronglyMeasurable.integral_prod_right'.measurable

theorem paired_self (W : Rate) (hf : PositiveDensity f) (p : Pair) :
    paired W f f p = densityExcess W f p := by
  have he (σ : Direction) : densityIncrement f p σ = mirrorSum (product f f) p σ := by
    rw [densityIncrement,mul_comm,reflectedGain_eq hf]
  rw [densityExcess_eq]
  simp_rw [he]
  rfl

theorem collision_self (b : Angular) (γ : ℝ) (hf : PositiveDensity f) :
    collision (full b γ) f f = softQ b γ f := by
  funext v
  rw [collision,softQ,← densityProjection_eq]
  simp_rw [paired_self _ hf]

theorem Second.flux_int (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    Integrable (flux W f g p) surface :=
  ((b.second_integrable (incoming p)).const_mul _).mono'
    ((flux_meas W hf.continuous.measurable hg.continuous.measurable).comp
      measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (hf.angular hg hb hw p))

end Decay

end FengWangKac.Boltzmann
