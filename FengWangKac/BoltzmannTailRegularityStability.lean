import FengWangKac.BoltzmannTailRegularityRadius

/-! # Uniform two-sided regularity from L¹ proximity to a regular reference slice -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem stable (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) (hK : 0 ≤ K) (hm : κ < m) :
    ∃ ε > (0:ℝ), ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ T ≥ τ,
      ∀ g, Density g → Growth g 0 K m → velocityL1 (u T) g ≤ ε →
      0 ≤ T-d ∧ ∀ t ∈ Icc (T-d) (T+d), ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨a,ha,d,hd,M,hM,h⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (one_radius hl hb he hk hτ (le_add_of_nonneg_left hK : 1 ≤ K+1) hm)).exists
  exact ⟨a^m,Real.rpow_pos_of_pos ha.1 _,d,hd,M,hM,fun T hT g hg hh hε =>
    h T hT (above (hl.density _ (hτ.le.trans hT)) hg hh (by linarith) ha.1 hε)⟩

theorem near_bounded (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hτ : 0 < τ) (hK : 0 ≤ K) :
    ∃ ε > (0:ℝ), ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ T ≥ τ,
      ∀ g, Density g → (∀ᵐ v, g v ≤ K) → velocityL1 (u T) g ≤ ε →
      0 ≤ T-d ∧ ∀ t ∈ Icc (T-d) (T+d), ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨ε,hε,d,hd,M,hM,h⟩ := stable hl hb rfl (by linarith : 2 ≤ -(γ+ν₀))
    hτ (by positivity : 0 ≤ π*4/3*K) (by linarith [S.soft.1,hb.exponent.1] : -(γ+ν₀) < 3)
  exact ⟨ε,hε,d,hd,M,hM,fun T hT g hg hh => h T hT g hg (of_bounded hg hh hK le_rfl)⟩

theorem regular (hd : 0 < d) (hM : 0 < M)
    (hh : ∀ t ∈ Icc (T-d) (T+d), ∀ᵐ v ∂volume, u t v ≤ M) :
    LocallyBounded u T := by
  refine ⟨d,hd,M,hM,fun t ht => hh t ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
  exact ⟨by linarith,by linarith⟩

theorem separated (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hτ : 0 < τ) (hK : 0 ≤ K) :
    ∃ ε > (0:ℝ), ∀ T ≥ τ, T ∈ singular u →
      ∀ g, Density g → (∀ᵐ v, g v ≤ K) → ε < velocityL1 (u T) g := by
  obtain ⟨ε,hε,d,hd,M,hM,h⟩ := near_bounded hl hb hc hτ hK
  exact ⟨ε,hε,fun T hT hs g hg hh => lt_of_not_ge fun he =>
    hs.2 (regular hd hM (h T hT g hg hh he).2)⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
