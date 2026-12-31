import FengWangKac.BoltzmannHSEadContinuity

/-! # Summability of maximal ball masses for viscosity solutions -/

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

theorem approximants (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) :
    ∃ R > (0:ℝ), ∀ n, ∀ t ≥ 0, ∀ s > (0:ℝ), ∀ i : ℕ,
      (∑ j ∈ Finset.range i, envelope m (2+ν₀) (scale s j) (S.path n t)) ≤
        R*(1+S.dissipation n t) := by
  obtain ⟨K,_,hk⟩ := S.moments 2
  let M := max K (Fisher.information f)
  obtain ⟨R,hR,h⟩ := moving hb hu M (Fisher.cubicCap f) hm
  refine ⟨R,hR,fun n t ht s hs i => ?_⟩
  obtain ⟨_,_,_,_,_,hc⟩ := S.slice n ht
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) M :=
    ⟨Relaxation.weight_int hc (by decide),(hk n t ht).trans (le_max_left _ _)⟩
  have hd := (Partial.Dominates.of_scheme S n).diss hb.folded (S.kinetic n) hc
  have he := h (S.kinetic n) hc h₂ (S.cubic n ht)
    ((S.information n ht).trans (le_max_right _ _)) i
  exact (LocalMass.sum_bound (zero_le_one.trans hm) hs he.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hR.le)

theorem limiting (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) :
    ∃ R > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s > (0:ℝ), ∀ i : ℕ,
      (∑ j ∈ Finset.range i, envelope m (2+ν₀) (scale s j) (u t)) ≤
        R*(2+(S.limitCost φ t).toReal) := by
  obtain ⟨R,hR,he⟩ := approximants S hb hu hm
  refine ⟨R,hR,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (S.finite_cost φ)] with t ht hc
  intro s hs i
  have ht' := (mem_Ioi.mp ht).le
  have hl := tendsto_finset_sum (Finset.range i)
    (fun j _ => path_limit h (zero_le_one.trans hm) (scale_pos hs j) (2+ν₀) ht')
  refine le_of_tendsto_of_frequently hl ?_
  apply (S.cost_frequently (mem_Ioi.mp ht) hc).mono
  intro n hn
  exact (he (φ n) t ht' s hs i).trans (mul_le_mul_of_nonneg_left (by linarith) hR.le)

theorem series_limit (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) :
    ∃ R > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ s > (0:ℝ),
      Summable (fun j => envelope m (2+ν₀) (scale s j) (u t)) ∧
      (∑' j, envelope m (2+ν₀) (scale s j) (u t)) ≤
        R*(2+(S.limitCost φ t).toReal) := by
  obtain ⟨R,hR,he⟩ := limiting h hb hu hm
  refine ⟨R,hR,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,he] with t ht hc
  intro s hs
  have hd := h.density t (mem_Ioi.mp ht).le
  have h₀ (j : ℕ) := envelope_nn (zero_le_one.trans hm) hd.integrable hd.nonneg
    (2+ν₀) (scale_pos hs j)
  have hi := summable_of_sum_range_le h₀ (hc s hs)
  exact ⟨hi,le_of_tendsto' hi.hasSum.tendsto_sum_nat (hc s hs)⟩

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
