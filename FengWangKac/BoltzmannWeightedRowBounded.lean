import FengWangKac.BoltzmannWeightedRowControl
import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # Local stability for bounded viscosity limits in a wider exponent range -/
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

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

open PolynomialLimit WeightedEndpoint Partial Partial.Smoothing

theorem bounded
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hr : ν₀*(1-ν₀) < 2*(γ+3))
    (hs : 0 ≤ s) (ht : s ≤ t) (hM : 0 < M)
    (hm : ∀ᵐ r ∂volume.restrict (Ioc s t), ∀ᵐ v, u r v ≤ M) :
    ShortControl b γ u s t := by
  have hν : ν₀ < 1 := by linarith only [hc,S.soft.1]
  let A := -γ-2-ν₀
  have ha : 0 < A := by unfold A; linarith
  obtain ⟨κ,hk,he,hu,hv⟩ := range ha ⟨hb.exponent.1,hν⟩ (by unfold A; nlinarith only [hr])
  have hκ : ν₀+κ ∈ Ioo (0:ℝ) 1 := ⟨add_pos hb.exponent.1 hk.1,by linarith [hk.2]⟩
  let B := (Morrey.price (-2-(ν₀+κ)) + Fisher.information f) * M^(ν₀+κ)
  let L := (1+|B|)^κ⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hL' : B ≤ L^κ := by
    unfold L
    rw [Real.rpow_inv_rpow (by positivity) hk.1.ne']
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  apply weighted_control (Z := fun _ => L) hl hb hs ht hν rfl hk.1 he hu hv
  · exact ((major_integrable 0 S φ (hs.trans ht)).mono_set
      (Ioc_subset_Ioc_left hs)).mul_const _
  filter_upwards [hm,ae_restrict_mem measurableSet_Ioc] with r h h'
  have h₀ := hs.trans h'.1.le
  have hF : 1 ≤ WeightedEndpoint.major 0 S φ r := by
    unfold WeightedEndpoint.major
    exact one_le_two.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  refine ⟨hL,?_⟩
  rw [show -2-ν₀-κ = -2-(ν₀+κ) by ring]
  intro w
  exact (bounded_potential (hl.density _ h₀) (inverse_of_limit hl h₀) hκ hM h w).trans
    (hL'.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) hF))

theorem local_control
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hr : ν₀*(1-ν₀) < 2*(γ+3))
    (hs : 0 ≤ s) (hh : LocallyBounded u s) :
    ∃ t > s, ShortControl b γ u s t := by
  obtain ⟨d,hd,M,hM,hm⟩ := hh
  have ht := lt_add_of_pos_right s (half_pos hd)
  refine ⟨_,ht,bounded hl hb hc hr hs ht.le hM ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  apply hm t
  rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht'.1)]
  linarith only [ht'.2,hd]

theorem compact_control
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hr : ν₀*(1-ν₀) < 2*(γ+3))
    (hs : 0 < s) (ht : s ≤ t) (he : Icc s t ⊆ smoothTimes u) :
    ShortControl b γ u s t := by
  obtain ⟨M,hM,hm⟩ := compact_bound isCompact_Icc he
  exact bounded hl hb hc hr hs.le ht hM
    ((ae_restrict_mem measurableSet_Ioc).mono fun r h => hm r (Ioc_subset_Icc_self h))

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
