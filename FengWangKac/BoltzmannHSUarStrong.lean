import FengWangKac.BoltzmannHSUarScheffe

/-! # Strong continuity and classical evolution of every Fisher-controlled hierarchy -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
theorem hier_converges (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hs : ∀ i, 0 ≤ r₁ i) (ht : 0 ≤ t) (hl : Tendsto r₁ atTop (𝓝 t))
    (k : ℕ) : Marginal.Converges (fun i => U₀ k (r₁ i)) (U₀ k t) I := by
  refine ⟨Eventually.of_forall fun i => hu.law _ _ (hs i),(hu.law k _ ht).integrable,
    Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have hs₀ : Tendsto ParticleFI.scale atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs₁ : Tendsto (fun m => 2 * (ParticleFI.scale m * (k*I))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hs₀.mul_const (k*I)).const_mul 2
  obtain ⟨m,hm⟩ := (hs₁.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [(smooth_tendsto hu hb hγ hs ht hl k m).eventually
    (gt_mem_nhds (half_pos he))] with i hi
  have hv : 0 ≤ variation (U₀ k (r₁ i)) (U₀ k t) := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hv]
  exact (smooth_transfer (hu.law _ _ (hs i)) (hu.law _ _ ht) m).trans_lt
    ((add_lt_add hm hi).trans_eq (add_halves _))

theorem continuous_external (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hp : Lip P₀ L) :
    ContinuousOn (fun t => external (full b γ) (U₀ (k+1) t) P₀) (Ici (0:ℝ)) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro t
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro q hq
  have ht : Tendsto (fun i => (q i).val) atTop (𝓝 t.val) :=
    (continuous_subtype_val.tendsto t).comp hq
  have hl := hier_converges hu hb hγ (fun i => (q i).property) t.property ht (k+1)
  exact tendsto_finset_sum Finset.univ fun i _ =>
    hl.collision hb hγ (Fin.succ_ne_zero i) (hp.pull (observe k))

theorem primitive_on_halfline {G H : ℝ → ℝ}
    (hc : ContinuousOn H (Ici 0)) (he : ∀ s ≥ 0, G s - G 0 = ∫ r in (0:ℝ)..s, H r)
    (ht : 0 ≤ t) : HasDerivWithinAt G (H t) (Ici 0) t := by
  have hc' := hc.mono (Icc_subset_Ici_self (a := (0:ℝ)) (b := t+1))
  have hi : IntervalIntegrable H volume 0 t := (hc.mono (Icc_subset_Ici_self (b := t))).intervalIntegrable_of_Icc ht
  have hm : StronglyMeasurableAtFilter H (𝓝[Icc 0 (t+1)] t) :=
    ⟨Icc 0 (t+1),self_mem_nhdsWithin,hc'.aestronglyMeasurable measurableSet_Icc⟩
  have hm' : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  letI : Fact (t ∈ Icc 0 (t+1)) := ⟨hm'⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 (t+1)) hi hm
    (hc' t hm')
  have hz := hd.mono_of_mem_nhdsWithin (s := Ici 0) (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (by linarith : t < t+1))] with r hr hr' using ⟨hr,hr'⟩)
  exact (hz.add_const (G 0)).congr (fun r hr => sub_eq_iff_eq_add.mp (he r hr))
    (sub_eq_iff_eq_add.mp (he t ht))

theorem hier_derivative (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (ht : 0 ≤ t) (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    HasDerivWithinAt (fun s => expect (U₀ k s) P₀)
      (external (full b γ) (U₀ (k+1) t) P₀) (Ici 0) t :=
  primitive_on_halfline (continuous_external hu hb hγ hl)
    (fun _ hs => (hu.equation le_rfl hs hr hl hM).2) ht

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
