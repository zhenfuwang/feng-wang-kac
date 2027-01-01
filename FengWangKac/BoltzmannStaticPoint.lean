import FengWangKac.BoltzmannStaticEnvelope
import FengWangKac.BoltzmannSamplingCriterion

/-! # Weak pair convergence and entropic chaos at an isolated time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}
variable {r₀ N₀ : ℕ} {F₁ : Configuration k₁ → ℝ} {U₁ : ∀ k, ℝ → Configuration k → ℝ}
open Continuation.Partial.Smoothing Appendix Appendix.ClassicalUpgrade
open EntropySupport KacFisherPropagation
variable {S₁ : Scheme b γ f} {ρ₀ : ℕ → ℕ}
variable {A₁ : Mixture b γ f I U₁}
open Renewal.Sampling

theorem compact_chaos (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T, WeakPairConvergence (particles hf.slice hb.folded hγ) u t →
      entropyAt (particles hf.slice hb.folded hγ) u n t ≤ ε := by
  obtain ⟨K,hK,h⟩ := envelope hl hf hb hν hγ hg hd 1
  let R := max 1 (K/(ε/2))
  have hR : 1 ≤ R := le_max_left _ _
  have hr := zero_lt_one.trans_le hR
  have hi : K * R⁻¹ ≤ ε/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ (half_pos hε)).mp (le_max_right _ _)
  filter_upwards [h R hR T (ε/2) (half_pos hε)] with n hn t ht hp
  obtain ⟨ρ,U,hu,A,ha⟩ := hn
  have he := weak_factors hl hf hb hν hγ hg hd ht.1 hp ρ U hu
  have hh := ha t ht
  rw [mixture_zero hl (first_of_power hb hν) ht.1 A he,mul_zero,add_zero,pow_one] at hh
  linarith only [hh,hi]

/-- Convergence at any one nonnegative time can be tested using only the
two-particle law at that time. No hypothesis on earlier times is needed. -/
theorem point_iff_pair (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ht : 0 ≤ t) :
    CompactChaos.Point (particles hf.slice hb.folded hγ) u t ↔ WeakPairConvergence (particles hf.slice hb.folded hγ) u t := by
  refine ⟨fun hp => weak_of_factors hl hf hb hν hγ hg hd ht
    (Renewal.point_factors hl hf hb hν hγ hg hd ht hp),fun hp => ?_⟩
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have he := tensor_pair_congr (CompactChaos.finite hl hf hb.folded hγ hn ht) (version_eq hl ht)
    exact hy.trans_le he.entropy_nonneg
  filter_upwards [compact_chaos hl hf hb hν hγ hg hd t (half_pos hy)] with n hn
  exact (hn t ⟨ht,le_rfl⟩ hp).trans_lt (half_lt_self hy)

/-- The convergence is simultaneous over the entire set of times at which
weak two-label convergence holds, whether or not that set is bounded. -/
theorem simultaneous (hl : S₁.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ ≤ -2) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≥ 0, WeakPairConvergence (particles hf.slice hb.folded hγ) u t →
      entropyAt (particles hf.slice hb.folded hγ) u n t ≤ ε := by
  obtain ⟨T,_,hT⟩ := (Late.joint hl hf hb hγ hg hd hc).entropy ε hε
  have hν : ν₀ < 1 := by linarith [hγ.1]
  filter_upwards [hT,compact_chaos hl hf hb hν hγ hg hd T hε] with n hn hh t ht hp
  rcases le_total t T with h|h
  · exact hh t ⟨ht,h⟩ hp
  exact hn t h

end Static
end Late
end FengWangKac.Boltzmann
