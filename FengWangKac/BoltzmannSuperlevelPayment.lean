import FengWangKac.BoltzmannSuperlevelLeak

/-! # The outgoing excess is integrable for the physical kernel -/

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

theorem tight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F₀ : Ω → ℝ}
    (h : ∀ ε > 0, Expected μ F₀ (K+ε)) : Expected μ F₀ K :=
  ⟨(h 1 one_pos).integrable,le_of_forall_pos_le_add fun ε hε => (h ε hε).le⟩

theorem remove (hb : b.Folded) (hn : ∀ e, 0 ≤ F e)
    (hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), Expected (full (angleCut b ε) γ).law F K) :
    Expected (full b γ).law F K := by
  obtain ⟨δ,hδ,h⟩ := exists_seq_forall_of_frequently hh.frequently
  have he : Expected events (fun e => full b γ e * F e) K := by
    refine expected_limit (V := fun i e => full (angleCut b (δ i)) γ e * F e)
      (fun i => ⟨(full _ _).pair.law_integrable.mp (h i).integrable,
        ((full _ _).pair.law_integral F).symm.trans_le (h i).le⟩)
      (fun i e => mul_nonneg ((full _ _).nonneg _) (hn _)) ?_
    exact ae_of_all _ fun e => tendsto_const_nhds.congr' ((hδ.eventually
      (rate_eq hb γ e)).mono fun i hi => congrArg (· * F e) hi.symm)
  exact ⟨(full b γ).pair.law_integrable.mpr he.integrable,
    ((full b γ).pair.law_integral _).trans_le he.le⟩

theorem pay (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hM : 0 < M) (hi : Integrable (difference f) (full b γ).law)
    (hj : Integrable (load M f) ((spinLaw γ).prod volume)) :
    Expected (full b γ).law (leak M f)
      (4*b.betaTwo*(M*amount γ M f) - 2*applyGate M f (flux b γ f)) := by
  refine tight fun ε hε => remove hb (leak_nn hf M) ?_
  have hd := ((gate_limit hf hb hi M).const_mul 2).eventually
    (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hd,eventually_good_cut hb] with δ hδ hc
  have hu := cutoff_transfer hi (difference_meas hf.measurable) (angle_le b γ δ)
  refine (pay_cut hf hγ (angleCut_folded hb δ) hc.cutoff hM hu hj).trans ?_
  have hl := mul_le_mul_of_nonneg_right (Angular.beta_mono (angleCut_le b δ))
    (mul_nonneg hM.le (amount_nn hf γ M))
  unfold applyGate
  linarith only [hl,hδ]

theorem pay_of_bound (hf : Density f) (hγ : VerySoft γ) (hb : b.Folded)
    (hM : 0 < M) (hi : Integrable (difference f) (full b γ).law)
    (hh : ∀ v, Expected volume (fun w => ‖w-v‖^γ * f w) K) (hK : 0 ≤ K) :
    Expected (full b γ).law (leak M f)
      (4*b.betaTwo*K*(M*size M f) - 2*applyGate M f (flux b γ f)) := by
  have hg := gate_meas hf.measurable M
  have hm := hf.measurable
  have ht : Expected volume (gate M f) (size M f) := ⟨gate_int hf hM,le_rfl⟩
  have hp : Expected volume (weightedPair γ (gate M f) f) (K*size M f) := by
    refine Fisher.Temporal.joint (by unfold weightedPair; fun_prop)
      (fun p => mul_nonneg (gate_mem _ _ _).1 (mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _))) (ht.scale hK)
      (ae_of_all _ fun v => ?_)
    rw [mul_comm]
    exact (hh v).scale (gate_mem _ _ _).1
  have hu := load_bound hf γ hp
  refine (pay hf hγ hb hM hi hu.integrable).trans (sub_le_sub_right ?_ _)
  have ha : amount γ M f ≤ K * size M f := hu.le
  have hs := b.second_pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hM.le)
    (by positivity : 0 ≤ 4*b.betaTwo)).trans_eq (by ring)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
