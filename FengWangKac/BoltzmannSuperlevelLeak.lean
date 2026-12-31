import FengWangKac.BoltzmannSuperlevelPeak

/-! # Retaining the excess that leaves a high-density set in a collision -/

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

def leak (M : ℝ) (f : Velocity → ℝ) (e : Event) :=
  excess M f (before e).1 * f (before e).2 * (1 - gate M f (after e).1)

theorem leak_nn (hf : Density f) (M : ℝ) (e : Event) : 0 ≤ leak M f e :=
  mul_nonneg (mul_nonneg (excess_nn _ _ _) (hf.nonneg _))
    (sub_nonneg.mpr (gate_mem _ _ _).2)

theorem leak_meas (hf : Density f) (M : ℝ) : Measurable (leak M f) := by
  have hm : Measurable (excess M f) := (hf.measurable.sub measurable_const).max measurable_const
  exact ((hm.comp measurable_fst.fst).mul (hf.measurable.comp measurable_fst.snd)).mul
    (measurable_const.sub ((gate_meas hf.measurable M).comp continuous_outgoing.measurable.fst))

theorem absorb (hf : Density f) (M : ℝ) (e : Event) :
    leak M f e ≤
      M * ((outgoingMass M f e - incoming M f e) +
        (outgoingMass M f (reversal e) - incoming M f (reversal e))) -
      (tested M f e + tested M f (reversal e)) := by
  simp only [leak,tested,difference,incoming,outgoingMass,before_reverse,after_reverse,product]
  rw [← exact_split]
  generalize (before e).1 = v
  generalize (before e).2 = w
  generalize (after e).1 = v'
  generalize (after e).2 = w'
  have h₁ := hf.nonneg w
  have h₂ := hf.nonneg w'
  unfold gate
  split <;> split
  · exact le_of_eq (by ring)
  · next _ h' => linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h') h₂]
  · next h h' =>
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) h₁,
        mul_le_mul_of_nonneg_right h'.le h₂]
  simp

theorem add_reverse {F : Event → ℝ} (hi : Integrable F W.law) :
    Integrable (fun e => F e + F (reversal e)) W.law ∧
    (∫ e, F e + F (reversal e) ∂W.law) = 2*(∫ e, F e ∂W.law) := by
  have hj : Integrable (fun e => F (reversal e)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hi
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,W.reverse_preserving.integral_comp',two_mul]

theorem pay_cut (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hc : b.Cutoff) (hM : 0 < M)
    (hi : Integrable (difference f) (full b γ).law)
    (hj : Integrable (load M f) ((spinLaw γ).prod volume)) :
    Expected (full b γ).law (leak M f)
      (4*b.betaTwo*(M*amount γ M f) - 2*applyGate M f (Q (full b γ) f f)) := by
  obtain ⟨hn,he⟩ := incoming_integral hf hc hj
  obtain ⟨ho,hu⟩ := outgoing_integral hf hc hb hγ hj
  have ht : Integrable (tested M f) (full b γ).law := hi.bdd_mul
    ((gate_meas hf.measurable M).comp measurable_fst.fst).aestronglyMeasurable
    ⟨1,fun _ => gate_bound _ _ _⟩
  obtain ⟨h₁,e₁⟩ := add_reverse (W := full b γ) (ho.sub hn)
  obtain ⟨h₂,e₂⟩ := add_reverse (W := full b γ) ht
  have hi' := (h₁.const_mul M).sub h₂
  have hl := hi'.mono' (leak_meas hf M).aestronglyMeasurable
    (ae_of_all _ fun e => (Real.norm_of_nonneg (leak_nn hf M e)).trans_le (absorb hf M e))
  refine ⟨hl,(integral_mono hl hi' (absorb hf M)).trans ?_⟩
  have hx : applyGate M f (Q (full b γ) f f) =
      ∫ e, tested M f e ∂(full b γ).law :=
    (collision_test hi (gate_meas hf.measurable M) (gate_bound M f)).trans
      ((full b γ).pair.law_integral (tested M f)).symm
  rw [integral_sub' (h₁.const_mul M) h₂,integral_const_mul,e₁,e₂,integral_sub' ho hn,hx,he]
  linarith only [mul_le_mul_of_nonneg_left hu hM.le]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
