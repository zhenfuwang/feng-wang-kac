import FengWangKac.BoltzmannSuperlevelCut
import FengWangKac.BoltzmannSuperlevelAngular

/-! # An upper bound on the full non-cutoff flux tested on a superlevel set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def constant (b : Angular) (γ I : ℝ) := 2*b.betaTwo*(Morrey.price γ + I)

theorem constant_nn (b : Angular) (γ : ℝ) (hI : 0 ≤ I) : 0 ≤ constant b γ I :=
  mul_nonneg (mul_nonneg zero_le_two b.second_pos.le) (add_nonneg (Morrey.price_nonneg _) hI)

theorem cutoff_bound (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hc : b.Cutoff) (hM : 0 < M)
    (hi : Integrable (difference f) (full b γ).law)
    (hj : Integrable (load M f) ((spinLaw γ).prod volume)) :
    (∫ v, gate M f v * Q (full b γ) f f v) ≤ 2*b.betaTwo*(M*amount γ M f) := by
  obtain ⟨hn,he⟩ := incoming_integral hf hc hj
  obtain ⟨ho,hu⟩ := outgoing_integral hf hc hb hγ hj
  refine (integrate_reverse hf hi ho hn).trans ?_
  rw [he]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) hM.le).trans_eq (by ring)

theorem flux_bound (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hM : 0 < M) (hd : InverseBound f I)
    (hi : Integrable (difference f) (full b γ).law) :
    (∫ v, gate M f v * flux b γ f v) ≤
      constant b γ I * M^(-2-γ) * (M * size M f + tail M f) := by
  have hj := load_bound hf γ (incoming_bound hf hd hγ hM)
  refine le_of_tendsto (gate_limit hf hb hi M) ?_
  filter_upwards [eventually_good_cut hb] with ε hε
  have hu := cutoff_transfer hi (difference_meas hf.measurable) (angle_le b γ ε)
  refine (cutoff_bound hf hγ (angleCut_folded hb ε) hε.cutoff hM hu hj.integrable).trans ?_
  have hx := mul_le_mul_of_nonneg_left hj.le hM.le
  rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at hx
  have hh := Angular.beta_mono (angleCut_le b ε)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh zero_le_two) hx
    (mul_nonneg hM.le (amount_nn hf _ _)) (mul_nonneg zero_le_two b.second_pos.le)).trans_eq ?_
  unfold constant coefficient
  ring

theorem evolution (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) :
    (∫ v, gate M (u t) v * flux b γ (u t) v) ≤
      constant b γ (Fisher.information f) * M^(-2-γ) * (M * size M (u t) + tail M (u t)) :=
  flux_bound (hl.density _ ht) S.soft S.base.folded hM (inverse_of_limit hl ht)
    (hl.difference_integrable ht)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
