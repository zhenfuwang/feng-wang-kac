import FengWangKac.BoltzmannSharpPeakEndpoint
import FengWangKac.BoltzmannFullRangeClassical
import FengWangKac.BoltzmannSuperlevelSingular

/-! # Pointwise convergence of the reciprocal height even at singular times -/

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
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}

theorem regular (hν : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (ht : t ∈ smoothTimes (version S φ)) :
    Tendsto (fun n => height (S.path (φ n) t)) atTop (𝓝 (height (version S φ t))) := by
  have hc := FullRange.classical_solution hν hb h
  have hs := (FullRange.convergence hν hb h isCompact_singleton (singleton_subset_iff.mpr ht)).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs 0 0 (ε/2) (half_pos hε)] with n hn
  have he (v : Velocity) : |S.path (φ n) t v - version S φ t v| ≤ ε/2 :=
    (hn t (mem_singleton t)).size.bound v
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) (show 0 < t from ht.1).le
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) (half_lt_self hε)
  · rw [neg_le_sub_iff_le_add]
    apply ciSup_le
    intro v
    linarith only [dominates hf v,(abs_le.mp (he v)).1]
  · apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro v
    linarith only [at_regular hc ht v,(abs_le.mp (he v)).2]

theorem unbounded (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : t ∈ singular u) :
    Tendsto (fun n => height (S.path (φ n) t)) atTop atTop := by
  have h := mt (Superlevel.regular_height_iff hl hb hc ht.1).mpr ht.2
  refine tendsto_atTop.2 fun B => ?_
  by_contra he
  refine h ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [hl.pointwise t ht.1.le] with v hv
  refine le_of_tendsto_of_frequently hv ?_
  exact (show ∃ᶠ n in atTop, ¬ B ≤ height (S.path (φ n) t) from not_eventually.mp he).mono fun n hn => by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht.1.le
    exact (dominates hf v).trans ((le_of_not_ge hn).trans (le_max_left _ _))

theorem zero (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : t ∈ singular u) :
    height (version S φ t) = 0 := by
  have h := mt (Superlevel.regular_height_iff hl hb hc ht.1).mpr ht.2
  refine Real.iSup_of_not_bddAbove ?_
  rintro ⟨M,hm⟩
  refine h ⟨max M 0,le_max_right _ _,?_⟩
  filter_upwards [version_eq hl ht.1.le] with v hv
  exact hv.symm.trans_le ((hm (mem_range_self v)).trans (le_max_left _ _))

theorem inverse_limit (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < t) (hp : 0 < p) :
    Tendsto (fun n => height (S.path (φ n) t)^(-p)) atTop
      (𝓝 (height (version S φ t)^(-p))) := by
  by_cases hs : t ∈ singular u
  · rw [zero hl hb hc hs,Real.zero_rpow (by linarith : -p ≠ 0)]
    exact (tendsto_rpow_neg_atTop hp).comp (unbounded hl hb hc hs)
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hr : t ∈ smoothTimes (version S φ) := by
    rw [FullRange.version_times hν hb hl]
    exact ⟨ht,hs⟩
  have hu := FullRange.classical_solution hν hb hl
  have ha : 0 < height (version S φ t) :=
    ((version_density hl ht.le).pos 0).trans_le (at_regular hu hr 0)
  exact (regular hν hb hl hr).rpow_const (Or.inl ha.ne')

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
