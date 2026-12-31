import FengWangKac.BoltzmannHSEadLebesgue

/-! # Vanishing of critical mass growth in arbitrarily short backward averages -/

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

def Vanishing (m α : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ s in 𝓝[<] t, ∀ r ∈ Ioc 0 δ,
    (∫ a in Ioc s t, envelope m α r (u a)) ≤ ε*(t-s)

theorem vanishing (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (ht : t ∈ Ioc 0 T) (hd : ∀ i, Backward (tail m (2+ν₀) u i) t) :
    Vanishing m (2+ν₀) u t := by
  have h₂ : 0 < (2:ℝ)^(2+ν₀) := by positivity
  obtain ⟨_,_,he⟩ := series_limit h hb hu hm
  intro ε hε
  obtain ⟨n,hn⟩ := ((tail_tends m (2+ν₀) u t).eventually
    (gt_mem_nhds (div_pos hε h₂))).exists
  refine ⟨_,scale_pos zero_lt_one n,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1),
    hd n _ hn] with s hs hs' hh
  have hs₀ : 0 < s := hs'
  have hst : s < t := hs
  have hi := (tail_int h hb hu hm hT n).mono_set
    (Ioc_subset_Ioc hs₀.le ht.2)
  intro r hr
  have hu' := zero_le_one.trans hm
  have hc : IntegrableOn (fun a => envelope m (2+ν₀) r (u a)) (Ioc s t) :=
    ((time_continuous h hu' hr.1 (2+ν₀)).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs₀.le))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  refine le_trans (integral_mono_ae hc (hi.const_mul ((2:ℝ)^(2+ν₀))) ?_) ?_
  · have hl : Ioc s t ⊆ Ioi 0 := fun _ ha => hs₀.trans ha.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono hl le_rfl) he] with a ha hx
    exact below_tail (h.density a (hl ha).le) hu' (by linarith [hb.exponent.1])
      (hx 1 zero_lt_one).1 hr.1 hr.2
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh h₂.le).trans_eq (by field_simp)

theorem vanishing_ae (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Vanishing m (2+ν₀) u t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    tail_backward h hb hu hm hT] with t ht hd
  exact vanishing h hb hu hm hT ht hd

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
