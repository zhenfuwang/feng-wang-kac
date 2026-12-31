import FengWangKac.BoltzmannJumpGapSurface

/-! # Recovering a full-sphere discrepancy from an angular window and its reflection -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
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
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem fee_bound (hw : W.pair.Bounded K) (h : i ≠ j)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) :
    swing W h F ≤ 2 * ∫ V, (W.particle h).frequency V * F V := by
  have hb := Rate.bounded_particle h hw
  have ha : ∀ᵐ x ∂(W.particle h).law, |(W.particle h).move F x| ≤
      F ((W.particle h).target x) + F x.1 := by
    filter_upwards [(W.particle h).ae_target hp,(W.particle h).ae_first hp] with x hx hy
    unfold Jump.move
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hx,abs_of_nonneg hy])
  have hh := integral_mono_ae (hb.move hi).abs ((hb.target hi).add'' (hb.source hi)) ha
  rw [integral_add (hb.target hi) (hb.source hi),hb.source_integral hi,
    hb.target_integral hi,← two_mul] at hh
  exact hh

theorem compare_swing (hw : W.pair.Bounded K) (hu : W'.pair.Bounded B) (h : i ≠ j)
    (hi : Integrable F) (hs : ExchangeableDensity F)
    (hc : ∀ x, 1 ≤ W' x + M*(W x + W (flipDirection x))) :
    swing surfaceRate h F ≤ swing W' h F + 2*M*swing W h F := by
  let H := work W i j F
  let J := work W' i j F
  have ha : Integrable H (volume.prod surface) := work_int hw h hi
  have hb : Integrable J (volume.prod surface) := work_int hu h hi
  have hd := switch_preserving.integrable_comp_of_integrable ha
  have he : (∫ x, (H ∘ switchOut) x ∂volume.prod surface) = ∫ x, H x ∂volume.prod surface :=
    integral_preserving switch_preserving ha.aestronglyMeasurable
  have hy : ∀ᵐ x ∂(volume.prod surface), work surfaceRate i j F x ≤
      J x + M*(H x + (H ∘ switchOut) x) := by
    filter_upwards [gap_switch h hs] with x hx
    simp only [work,surfaceRate,H,J,Function.comp_apply,hx]
    have hv : event i j (switchOut x) = flipDirection (event i j x) := rfl
    rw [hv]
    have hz : 0 ≤ stepGap i j F x := abs_nonneg _
    linarith only [mul_le_mul_of_nonneg_right (hc (event i j x)) hz]
  have hv := integral_mono_ae (work_int surfaceBound h hi)
    (hb.add'' ((ha.add'' hd).const_mul M)) hy
  rw [integral_work _ h,integral_add hb ((ha.add'' hd).const_mul M),
    integral_const_mul,integral_add ha hd,he] at hv
  unfold H J at hv
  rw [integral_work _ h,integral_work _ h] at hv
  linarith only [hv]

end Late
end FengWangKac.Boltzmann
