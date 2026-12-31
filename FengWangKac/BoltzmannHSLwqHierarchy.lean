import FengWangKac.BoltzmannHSLwqDynamics
import FengWangKac.ParticleRatesCongr

/-! # Conservative initial laws and consistency in the limiting hierarchy -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

theorem tensor_block (hf : PositiveDensity f₀) (hk : k ≤ n) :
    marginalDensity hk (tensorDensity f₀) = tensorDensity f₀ := by
  funext V
  simp only [marginalDensity,leftMarginal,Function.comp_apply,tensorDensity_joinBlocks,
    integral_const_mul,tensorDensity_mass_one hf.mass,mul_one]

theorem Limit.initial (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (k : ℕ) :
    U k 0 =ᵐ[volume] tensorDensity f₀ := by
  obtain ⟨_,_,hw⟩ := hz.equation
  have hv : Tendsto (fun j => embed (block Z k (φ j) 0)) atTop (𝓝 (embed (U k 0))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (hu.point k le_rfl).congr' ?_
    filter_upwards [large hu.strict k] with j hj
    exact (dist_embed (hz.member hj.1 (Nat.le_of_succ_le hj.2) le_rfl).integrable
      (hu.integrable k _ le_rfl)).symm
  have hi := tensorDensity_integrable (N := k) hz.density.integrable
  have he : embed (U k 0) = embed (tensorDensity (N := k) f₀) := by
    refine tendsto_nhds_unique_of_eventuallyEq hv tendsto_const_nhds ?_
    filter_upwards [large hu.strict k] with j hj
    have hk := Nat.le_of_succ_le hj.2
    have ha := marginalDensity_congr ((hw _ hj.1).initial) hk
    rw [tensor_block hz.density hk] at ha
    exact Lp.ext ((embed_ae (hz.member hj.1 hk le_rfl).integrable).trans
      (by rw [block,dif_pos hk]; exact ha.trans (embed_ae hi).symm))
  exact (embed_ae (hu.integrable k 0 le_rfl)).symm.trans (he ▸ embed_ae hi)

theorem Limit.consistent (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (ht : 0 ≤ t)
    (ι : Fin k ↪ Fin n) : HasMarginalDensity (U n t) (U k t) ι := by
  intro P hm hp
  have h₁ := (hu.converges hz n ht).test (hm.comp (select_regular ι).continuous.measurable)
    (fun V => hp (select ι V))
  have h₂ := (hu.converges hz k ht).test hm hp
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [large hu.strict n,large hu.strict k] with j hj hj'
  let e := Fin.castLEEmb (Nat.le_of_succ_le hj.2)
  rw [← hz.expect_select hj.1 (Nat.le_of_succ_le hj.2) ht e
    (hm.comp (select_regular ι).continuous.measurable),
    ← hz.expect_select hj.1 (Nat.le_of_succ_le hj'.2) ht (ι.trans e) hm]
  rfl

/-- A hierarchy has the prescribed tensor initial condition, represents an
exchangeable consistent family, and obeys the infinite collision equations. -/
structure Hierarchy (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (I : ℝ)
    (U : ∀ k, ℝ → Configuration k → ℝ) : Prop where
  law : ∀ k t, 0 ≤ t → FisherLaw (U k t) I
  initial : ∀ k, U k 0 =ᵐ[volume] tensorDensity f
  consistent : ∀ {k n} (ι : Fin k ↪ Fin n) t, 0 ≤ t → HasMarginalDensity (U n t) (U k t) ι
  equation : ∀ {k s t L M} {P : Configuration k → ℝ}, 0 ≤ s → s ≤ t →
    ContDiff ℝ 2 P → Lip P L → (∀ V, ‖P V‖ ≤ M) →
      IntervalIntegrable (fun r => external (full b γ) (U (k+1) r) P) volume s t ∧
      expect (U k t) P - expect (U k s) P = ∫ r in s..t, external (full b γ) (U (k+1) r) P

theorem Limit.hierarchy (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) :
    Hierarchy b γ f₀ I U :=
  ⟨fun k _ => hu.law hz k, hu.initial hz,fun ι _ ht => hu.consistent hz ht ι,
    fun hs ht hr hl hM => hu.equation hz hs ht hr hl hM⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
