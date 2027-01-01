import FengWangKac.BoltzmannSharpGapSamples

/-! # The sampling estimate at the second critical line -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem fine_null (he : IsCompact E₀) (hz : volume E₀ = 0) (T : ℝ) :
    Fine E₀ 1 T := by
  intro ε hε
  obtain ⟨O,hO,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ _
    (show volume E₀ < ENNReal.ofReal ε by rw [hz]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ,hδ,hd⟩ := he.exists_thickening_subset_open ho hO
  have h₀ : volume O ≠ ⊤ := (hm.trans ENNReal.ofReal_lt_top).ne
  have hi (t : ℝ) : volume (O ∩ Ioc 0 t) ≠ ⊤ :=
    (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr h₀) |>.ne
  refine ⟨δ,hδ,fun t => volume.real (O ∩ Ioc 0 t),?_,?_,?_⟩
  · intro s _ t _ hst
    exact measureReal_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right hst)) (hi t)
  · refine (sub_le_self _ measureReal_nonneg).trans
      ((measureReal_mono inter_subset_left h₀).trans ?_)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  intro s t hs hst _ ht hh
  have hx : Ioc s t ⊆ O := by
    intro x h
    apply hd
    rw [mem_thickening_iff]
    refine ⟨t,ht,?_⟩
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith only [hh,h.1]
  have hu : Disjoint (O ∩ Ioc 0 s) (Ioc s t) :=
    disjoint_left.mpr fun _ hz' hr => hr.1.not_ge hz'.2.2
  have hl : O ∩ Ioc 0 t = (O ∩ Ioc 0 s) ∪ Ioc s t := by
    rw [← Ioc_union_Ioc_eq_Ioc hs hst.le,inter_union_distrib_left,inter_eq_right.mpr hx]
  dsimp only
  rw [hl,measureReal_union hu measurableSet_Ioc (hi s) ?_,Real.volume_real_Ioc_of_le hst.le,
    Real.rpow_one]
  · linarith
  · exact (measure_mono hx).trans_lt (lt_top_iff_ne_top.mpr h₀) |>.ne

theorem regular_samples (hz : volume (singular u) = 0) :
    ∀ s t : ℝ, 0 < s → s < t → ∃ x ∈ Ioo s t, x ∈ smoothTimes u := by
  intro s t hs hst
  by_contra! h
  have he : Ioo s t ⊆ singular u := fun x hx => by
    by_contra hn
    exact h x hx ⟨hs.trans hx.1,hn⟩
  have hn : volume (Ioo s t) ≤ volume (singular u) := measure_mono he
  rw [hz,Real.volume_Ioo] at hn
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).not_ge hn

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
