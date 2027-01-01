import FengWangKac.BoltzmannPhysicalPeakHeight

/-! # Two-sided continuity of negative height powers, including all unbounded slices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

theorem singular_zero (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : t ∈ singular u) (hp : 0 < p) :
    reciprocal (version S φ) p t = 0 := by
  have hc : γ+ν₀ ≤ -2 := by linarith [H.sum,H.positive]
  rw [reciprocal,SharpPeak.zero hl hb hc ht,Real.zero_rpow (neg_ne_zero.mpr hp.ne')]

theorem nn (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 < t) (p : ℝ) : 0 ≤ reciprocal (version S φ) p t := by
  apply Real.rpow_nonneg
  by_cases hs : t ∈ singular u
  · exact (SharpPeak.zero hl hb (by linarith [H.sum,H.positive]) hs).ge
  exact (on_regular H hl hb (show t ∈ smoothTimes u from ⟨ht,hs⟩)).1.le

theorem vanishing (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : t ∈ singular u) (hp : 0 < p) :
    Tendsto (reciprocal (version S φ) p) (𝓝 t) (𝓝 0) := by
  have hc : γ+ν₀ ≤ -2 := by linarith [H.sum,H.positive]
  have ha := mt (Superlevel.regular_height_iff hl hb hc ht.1).mpr ht.2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM,hε'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_rpow_neg_atTop hp).eventually (gt_mem_nhds hε))).exists
  have hf : 0 < Superlevel.tail M (u t) := by
    refine lt_of_le_of_ne (Superlevel.tail_nn _ _) fun he => ?_
    exact ha ⟨M,hM.le,(Superlevel.tail_zero (hl.density t ht.1.le) hM).mp he.symm⟩
  have hh := Superlevel.continuity hl (T := t+1) le_rfl hM
    (Z := fun _ => M) continuousOn_const (fun _ _ => le_rfl)
  have hv := (hh.continuousAt (Icc_mem_nhds ht.1 (lt_add_one _))).eventually (lt_mem_nhds hf)
  filter_upwards [hv,lt_mem_nhds ht.1] with r hr hr'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn H hl hb hr' p)]
  by_cases hs : r ∈ singular u
  · rwa [singular_zero H hl hb hs hp]
  obtain ⟨h₁,h₂⟩ := on_regular H hl hb (show r ∈ smoothTimes u from ⟨hr',hs⟩)
  have h₃ : M ≤ height (version S φ r) := by
    by_contra! h₀
    apply (ne_of_gt hr)
    apply (Superlevel.tail_zero (hl.density r hr'.le) hM).mpr
    filter_upwards [version_eq hl hr'.le] with v he
    exact he.symm.trans_le ((h₂ v).trans h₀.le)
  exact (Real.rpow_le_rpow_of_nonpos hM h₃ (neg_nonpos.mpr hp.le)).trans_lt hε'

theorem continuous_power (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hp : 0 < p) :
    ContinuousOn (reciprocal (version S φ) p) (Ioi 0) := by
  intro t ht
  by_cases hs : t ∈ singular u
  · rw [ContinuousWithinAt,singular_zero H hl hb hs hp]
    exact (vanishing H hl hb hs hp).mono_left nhdsWithin_le_nhds
  exact ((power_cont H hl hb (-p)).continuousAt
    ((FullRange.regular_open hb hl).mem_nhds (show t ∈ smoothTimes u from ⟨ht,hs⟩))).continuousWithinAt

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
