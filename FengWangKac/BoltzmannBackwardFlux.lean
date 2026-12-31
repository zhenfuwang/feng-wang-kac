import FengWangKac.BoltzmannBackwardAngle
import FengWangKac.BoltzmannHSLrTesting

/-! # A lower bound for the full collision flux against a positive probe -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

theorem probe_norm (hr : 0 < r) (ξ v : Velocity) : ‖probe ξ r v‖ ≤ 1 :=
  (Real.norm_of_nonneg (probe_pos _ _ _).le).trans_le (probe_le hr ξ v)

theorem reverse_drop (hf : PositiveDensity f) (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1)
    (ξ : Velocity) (x : Event) :
    -(loss f ξ r δ x) ≤ probe ξ r (before x).1 * Viscosity.difference f x +
      (probe ξ r (before (reversal x)).1 * product f f (after (reversal x)) -
      probe ξ r (before x).1 * product f f (after x)) := by
  simp only [Viscosity.difference,before_reverse,after_reverse,loss]
  have h := mul_le_mul_of_nonneg_right (outgoing_drop hr hd hu ξ x.1 x.2)
    (product_pos hf x.1).le
  simp only [before,after]
  linarith only [h]

theorem reverse_int {J L H : Event → ℝ} (hJ : Integrable J W.law)
    (hL : Integrable L W.law) (hH : Integrable H W.law)
    (h : ∀ x, -H x ≤ J x + (L (reversal x) - L x)) :
    -(∫ x, H x ∂W.law) ≤ ∫ x, J x ∂W.law := by
  have hR : Integrable (fun x => L (reversal x)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hL
  have he : (∫ x, L (reversal x) ∂W.law) = ∫ x, L x ∂W.law :=
    W.reverse_preserving.integral_comp' L
  have hb := integral_mono hH.neg (hJ.add (hR.sub hL)) h
  rw [integral_add' hJ (hR.sub hL),integral_sub' hR hL,he,sub_self,add_zero] at hb
  simp only [Pi.neg_def,integral_neg] at hb
  exact hb

theorem product_int (hf : PositiveDensity f) (hw : W.pair.Bounded K) :
    Integrable (fun x => product f f (after x)) W.law := by
  have hp : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have ht := hw.target hp
  simp only [Rate.pair_target] at ht
  exact ht

theorem cut_lower (hf : PositiveDensity f) (hw : W.pair.Bounded K)
    (hi : Integrable (Viscosity.difference f) W.law) (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1)
    (hj : Integrable (loss f ξ r δ) W.law) :
    -(∫ x, loss f ξ r δ x ∂W.law) ≤ ∫ v, probe ξ r v * Q W f f v := by
  let H := fun x : Event => probe ξ r (before x).1
  have hm : Measurable H := (probe_meas ξ r).comp measurable_fst.fst
  have hh : ∃ C, ∀ x, ‖H x‖ ≤ C := ⟨1,fun _ => probe_norm hr _ _⟩
  have hq := product_int hf hw
  let J := fun x => H x * Viscosity.difference f x
  let L := fun x => H x * product f f (after x)
  have hL : Integrable L W.law := hq.bdd_mul hm.aestronglyMeasurable hh
  have hJ : Integrable J W.law := hi.bdd_mul hm.aestronglyMeasurable hh
  have hb := reverse_int hJ hL hj (reverse_drop hf hr hd hu ξ)
  rw [collision_test hi (probe_meas ξ r) (probe_norm hr ξ)]
  exact hb.trans_eq (W.pair.law_integral J)

theorem lower (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ)
    (hf : PositiveDensity f) (hm : Measurable f)
    (hB : Expected volume (fun v => f v^3) B)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) (ξ : Velocity) (hr : 0 < r) :
    -((r⁻¹)^δ * angleMoment b δ * cost γ δ B * average f ξ r) ≤
      ∫ v, probe ξ r v * flux b γ f v := by
  have h₀ : Density f := ⟨hm,fun v => (hf.pos v).le,hf.integrable,hf.mass⟩
  have hl := loss_bound hb hγ hd hu ha hf hm hB ξ hr
  have hn : 0 < δ := by linarith [hγ.2]
  refine ge_of_tendsto (flux_test_limit h₀ hb.folded hi (probe_meas ξ r) (probe_norm hr ξ)) ?_
  filter_upwards [eventually_radius] with ε hε
  have hk := cutoff_frequency hb.folded hγ.nonpos hε.1 hε.2
  have hj := cutoff_transfer hl.integrable (loss_meas hm ξ r δ) (cutoff_le b γ ε)
  have hc := cutoff_transfer hi (difference_meas hm) (cutoff_le b γ ε)
  refine le_trans (neg_le_neg (le_trans ?_ hl.le)) (cut_lower hf hk hc hr hn hu hj)
  have hm' : (cutoff b γ ε).law ≤ (full b γ).law :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (cutoff_le b γ ε x))
  exact integral_mono_measure hm' (ae_of_all _ (loss_nn hf hr ξ δ)) hl.integrable

end Continuation.Backward
end FengWangKac.Boltzmann
