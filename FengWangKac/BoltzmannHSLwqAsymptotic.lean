import FengWangKac.BoltzmannHSLwqControl

/-! # The collision hierarchy when the number of particles increases -/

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

theorem Limit.internal_limit (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (ht : 0 ≤ t) (hp : Lip P₀ L) :
    Tendsto (fun j => internal (full b γ) (block Z k (φ j) t) P₀) atTop
      (𝓝 (internal (full b γ) (U k t) P₀)) := by
  unfold internal pairs
  refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    exact (hu.converges hz k ht).collision hz.first hz.soft h.ne hp
  simp only [if_neg h]
  exact tendsto_const_nhds

theorem Limit.external_limit (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (ht : 0 ≤ t) (hp : Lip P₀ L) :
    Tendsto (fun j => external (full b γ) (block Z (k+1) (φ j) t) P₀) atTop
      (𝓝 (external (full b γ) (U (k+1) t) P₀)) :=
  tendsto_finset_sum _ fun i _ =>
    (hu.converges hz (k+1) ht).collision hz.first hz.soft (Fin.succ_ne_zero i)
      (hp.pull (observe k))

theorem Limit.drift_limit (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (ht : 0 ≤ t) (hp : Lip P₀ L) :
    Tendsto (fun j => drift (full b γ) (φ j) (block Z k (φ j) t)
      (block Z (k+1) (φ j) t) P₀) atTop (𝓝 (external (full b γ) (U (k+1) t) P₀)) := by
  have hi := hu.internal_limit hz ht hp
  have he := hu.external_limit hz ht hp
  have ht' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu.strict.tendsto_atTop
  have hm : Tendsto (fun j => ((φ j:ℝ)-1)⁻¹) atTop (𝓝 0) :=
    by
      refine Tendsto.inv_tendsto_atTop (tendsto_atTop.2 fun r => ?_)
      filter_upwards [ht'.eventually (eventually_ge_atTop (r+1))] with j hj
      exact le_sub_iff_add_le.mpr hj
  have hh := (hm.mul (hi.add (he.const_mul ((1:ℝ)-k)))).add he
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [large hu.strict k] with j hj
  have hn : (2:ℝ) ≤ φ j := by exact_mod_cast hj.1
  have hx : (φ j:ℝ)-1 ≠ 0 := by linarith
  rw [drift,Nat.cast_sub (Nat.le_of_succ_le hj.2)]
  field_simp
  ring

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
