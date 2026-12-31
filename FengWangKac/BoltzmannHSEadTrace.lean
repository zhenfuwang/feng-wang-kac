import FengWangKac.BoltzmannHSEadVanishing

/-! # Vanishing critical Morrey mass uniformly over velocity centers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

theorem at_time (hd : Density (u t)) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hg : Summable (fun j => envelope m α (scale 1 j) (u t))) :
    Tendsto (fun r => envelope m α r (u t)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := (tail_tends m α u t).const_mul ((2:ℝ)^α)
  rw [mul_zero] at hp
  obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds hε)).exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (scale_pos zero_lt_one n))] with r hr hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (envelope_nn hm hd.integrable hd.nonneg _ hr)]
  exact (below_tail hd hm hα hg hr (le_of_lt hs)).trans_lt hn

theorem all_time (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), Vanishing m (2+ν₀) u t := by
  have he : Ioi (0:ℝ) = ⋃ i : ℕ, Ioc (0:ℝ) i := by
    ext s
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun hs => (exists_nat_ge s).imp (fun _ hi => ⟨hs,hi⟩),fun ⟨_,hs,_⟩ => hs⟩
  rw [he,ae_restrict_iUnion_iff]
  exact fun _ => vanishing_ae h hb hu hm (Nat.cast_nonneg _)

theorem monotone (hi : Integrable f) (hm : 0 ≤ m) (hM : m ≤ M) (α : ℝ) (hr : 0 < r) :
    envelope m α r f ≤ envelope M α r f :=
  sup_le hm fun _ hx => at_le hi α hr (hx.trans hM)

theorem smaller (h : S.Limit φ u) (ht : 0 < t) (hm : 0 ≤ m) (hM : m ≤ M)
    (hh : Vanishing M α u t) : Vanishing m α u t := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hh ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),he] with s hs hx
  intro r hr
  have hi (k : ℝ) (hk : 0 ≤ k) :
      IntegrableOn (fun a => envelope k α r (u a)) (Ioc s t) :=
    ((time_continuous h hk hr.1 α).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (show 0 < s from hs).le))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  refine le_trans (integral_mono_ae (hi _ hm) (hi _ (hm.trans hM)) ?_) (hx r hr)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact monotone (h.density a ((show 0 < s from hs).trans ha.1).le).integrable hm hM α hr.1

/-- At almost every positive time the critical Morrey ratios vanish as
the radius decreases. This holds on every compact velocity set, at that
time and in backward averages uniform over all smaller radii. -/
theorem trace (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ m ≥ (0:ℝ),
      Tendsto (fun r => envelope m (2+ν₀) r (u t)) (𝓝[>] 0) (𝓝 0) ∧
      Vanishing m (2+ν₀) u t := by
  have he : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ i : ℕ,
      Summable (fun j => envelope (1+i) (2+ν₀) (scale 1 j) (u t)) ∧
      Vanishing (1+i) (2+ν₀) u t := by
    refine ae_all_iff.mpr fun i => ?_
    have hi : 1 ≤ (1:ℝ)+i := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨_,_,hf⟩ := series_limit h hb hu hi
    filter_upwards [hf,all_time h hb hu hi] with t ht hv
    exact ⟨(ht 1 zero_lt_one).1,hv⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht hp
  intro m hm
  obtain ⟨i,hi⟩ := exists_nat_ge m
  have hM := hi.trans (le_add_of_nonneg_left zero_le_one)
  have hd := h.density t (mem_Ioi.mp hp).le
  exact ⟨at_time hd hm (by linarith [hb.exponent.1])
    (Summable.of_nonneg_of_le (tail_nn hm hd _)
      (fun j => monotone hd.integrable hm hM _ (scale_pos zero_lt_one j)) (ht i).1),
    smaller h hp hm hM (ht i).2⟩

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
