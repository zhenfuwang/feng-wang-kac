import FengWangKac.BoltzmannHSLrTesting

/-! # Weak testing by angular truncation without an L∞ bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


open Packets (cutVariation meanPair)

theorem density_test_cut (he : GoodCut b ε) (hγ : VerySoft γ) (hf : Density f)
    (hc : Continuous ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * Q (cutoff b γ ε) f f v) =
      meanPair (cutVariation b γ ε ψ) (velocityLaw f) (velocityLaw f) := by
  let W := cutoff b γ ε
  obtain ⟨hi,hq⟩ := Q_weak (he.part hγ).bounded hf.integrable hc.measurable hu
  have eq : (fun z : Event => product f f (before z) * collisionChange ψ z) =
      fun z => product f f z.1 * W.pair.move (pairSum ψ) z := by
    funext z
    rw [Jump.move,Rate.pair_target]
    simp only [collisionChange,before,after,pairSum,sub_add_eq_sub_sub]
  rw [eq] at hi hq
  have hh := Jump.test_generator (J := W.pair) (g := product f f) (f := pairSum ψ) hi
  refine hq.trans ((congrArg (fun x : ℝ => 1/2 * x) hh.symm).trans ?_)
  rw [hf.pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [Packets.cutVariation_generator he hγ hc]
  dsimp only [W]
  ring

theorem radial_upper (γ : ℝ) (p : Pair) :
    radialFactor γ (speed p) ≤ 1 + (speed p ^ (γ+2))^2 := by
  rcases (speed_nonneg p).eq_or_lt with h|h
  · rw [← h,radialFactor,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  rw [radialFactor_eq _ h]
  nlinarith [sq_nonneg (speed p ^ (γ+2) - 1)]

namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem radial (ht : 0 ≤ t) :
    Expected volume (fun p => (speed p ^ (γ+2))^2 * product (u t) (u t) p)
      (Relaxation.radialCost γ (Fisher.cubicCap f)) := by
  have hv := h.varying ht
  have hw : Varying volume
      (fun n => product (S.path (φ n) t) (S.path (φ n) t)) (product (u t) (u t)) :=
    (hv.compose Measure.quasiMeasurePreserving_fst).mul
      (hv.compose Measure.quasiMeasurePreserving_snd)
  let H (p : Pair) := (speed p ^ (γ+2))^2
  have hm : Measurable H := (continuous_speed.measurable.pow_const _).pow_const _
  have ha : Varying volume (fun _ => H) H :=
    ⟨fun _ => hm,hm,ae_of_all _ fun _ => tendsto_const_nhds⟩
  apply (ha.mul hw).expect
    (fun p => mul_nonneg (sq_nonneg _) ((h.density t ht).pair_nonneg p))
    (fun n p => mul_nonneg (sq_nonneg _) ((S.densities (φ n) ht).pair_nonneg p))
  intro n
  obtain ⟨_,_,_,_,_,hh⟩ := S.slice (φ n) ht
  exact singular_pair hh S.soft S.soft le_rfl (S.cubic _ ht)

theorem variation_test_limit (ht : 0 ≤ t) (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) :
    Tendsto (fun ε => meanPair (cutVariation b γ ε ψ) (velocityLaw (u t)) (velocityLaw (u t)))
      (𝓝[>] (0:ℝ)) (𝓝 (testRate b γ ψ (u t))) := by
  have hf := h.density t ht
  have hb := S.base.folded
  have hm := hf.measurable
  have hc : Measurable (product (u t) (u t)) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  simp_rw [testRate,hf.pair]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε =>
      ((Packets.cutVariation_meas b γ ε hd.continuous).mul hc).aestronglyMeasurable) ?_
    ((hf.pair_int.add'' (h.radial ht).integrable).const_mul (K*b.betaTwo)) ?_
  · filter_upwards with ε
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (hf.pair_nonneg p)]
    refine (mul_le_mul_of_nonneg_right (Packets.cutVariation_bound hb γ ε hd hK p)
      (hf.pair_nonneg p)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radial_upper γ p)
      (mul_nonneg hK.nonneg b.second_pos.le)) (hf.pair_nonneg p)).trans_eq ?_
    ring
  · exact ae_of_all _ fun p => (Packets.cutVariation_limit hb S.soft hd hK p).mul_const _

theorem test_flux (ht : 0 ≤ t) (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K)
    (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * flux b γ (u t) v) = testRate b γ ψ (u t) := by
  have hf := h.density t ht
  have hb := S.base.folded
  refine tendsto_nhds_unique (flux_test_limit hf hb (h.difference_integrable ht)
    hd.continuous.measurable hu) ((h.variation_test_limit ht hd hK).congr' ?_)
  filter_upwards [eventually_good_cut hb] with ε he
  exact (density_test_cut he S.soft hf hd.continuous hu).symm

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
