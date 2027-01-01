import FengWangKac.BoltzmannWeightedEndpointRegular
import FengWangKac.BoltzmannRightCostClosed

/-! # Divergence of weighted dissipation in a full neighborhood of any singular time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

open Partial Partial.Smoothing LocalMass LocalMass.Kato LocalMass.Kato.InteriorTrace

/-- Even a bounded subsequence at times converging to a singular time
would give the forbidden inverse moment on the singular slice itself. -/
theorem escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) (hn : Admissible (2+ν₀) ν₀ n)
    (hs : s ∈ singular u) (B : ℝ) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 s, B < PolynomialLimit.dissipation (n+1+21) S (φ z.1) z.2 := by
  have hu : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨K,hK,hh⟩ := scheme (n+1) S hb hu (s+1)
  apply by_contra
  intro h
  have hi : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 s, z.2 ∈ Icc 0 (s+1) :=
    tendsto_snd.eventually (Icc_mem_nhds hs.1 (lt_add_one s))
  obtain ⟨a,ha,hb'⟩ := exists_seq_forall_of_frequently ((not_eventually.mp h).and_eventually hi)
  apply hs.2
  refine (Superlevel.regular_inverse_iff hl hb (by linarith : 2+ν₀ = -(γ+ν₀))
    (by linarith [hb.exponent.1]) hn hs.1).mpr ⟨K*(1+max 0 B),by positivity,?_⟩
  refine RightCost.close_inverse hl hs.1.le (tendsto_fst.comp ha) (tendsto_snd.comp ha)
    (fun i => (hb' i).2.1) ?_
  intro i x
  exact (hh _ _ (hb' i).2 x).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((le_of_not_gt (hb' i).1).trans (le_max_right _ _))) hK.le)

theorem raw_escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+2*ν₀ = -2) (hn : Admissible (2+ν₀) ν₀ n)
    (hs : s ∈ singular u) (B : ℝ) :
    ∀ᶠ t in 𝓝 s, ENNReal.ofReal B < limitCost (n+1+21) S φ t := by
  obtain ⟨_,hj,_,ht,hh⟩ := eventually_prod_iff.mp (escape hl hb he hn hs (2+max 0 B))
  filter_upwards [ht,lt_mem_nhds hs.1] with t h ht'
  by_cases hf : limitCost (n+1+21) S φ t = ⊤
  · rw [hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨i,h₁,h₂⟩ := ((cost_frequently _ S ht' hf).and_eventually hj).exists
  have hb' := (hh h₂ h).trans_le h₁
  have hp : B < (limitCost (n+1+21) S φ t).toReal := by
    linarith only [hb',le_max_right (0:ℝ) B]
  have hp' : 0 < (limitCost (n+1+21) S φ t).toReal := by
    linarith only [hb',le_max_left (0:ℝ) B]
  exact ((ENNReal.ofReal_lt_ofReal_iff hp').mpr hp).trans_eq (ENNReal.ofReal_toReal hf)

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
