import FengWangKac.BoltzmannHSLwyHigh

/-! # The martingale law controls the low density tails on an infinite space -/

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

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

variable {B : ∀ n, Conditional A₁ I n}
variable {f₂ : (ℕ → Velocity) → Velocity → ℝ}
variable {Y₁ : (ℕ → Velocity) × Velocity → ℝ}

variable {a₁ a₂ : ℝ}

def smallMass (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (δ : ℝ) :=
  ∫ p, min (forecast B 0 p) δ ∂S.μ.prod volume

theorem smallMass_zero (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) :
    Tendsto (fun m => smallMass S B (scale m)) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (p : (ℕ → Velocity) × Velocity) :
      Tendsto (fun m => min (forecast B 0 p) (scale m)) atTop (𝓝 0) := by
    simpa only [min_eq_right (forecast_nonneg B 0 p)] using
      (tendsto_const_nhds (x := forecast B 0 p)).min hs
  have ht := tendsto_integral_of_dominated_convergence (μ := S.μ.prod volume)
    (F := fun m p => min (forecast B 0 p) (scale m)) (f := fun _ => (0:ℝ)) (forecast B 0)
    (fun m => ((forecast_meas B 0).min measurable_const).aestronglyMeasurable)
    (forecast_int S B 0)
    (fun m => ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (le_min (forecast_nonneg B 0 p)
        (show 0 ≤ scale m by unfold scale; positivity))]
      exact min_le_left _ _)
    (ae_of_all _ he)
  rw [integral_zero] at ht
  exact ht

theorem forecast_low (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hδ : 0 ≤ δ) (n : ℕ) :
    Expected (S.μ.prod volume) (fun p => min (forecast B n p) δ) (smallMass S B δ) := by
  let T := fun p : Configuration 0 × Velocity => if Function.uncurry (B 0).kernel p ≤ δ
    then (1:ℝ) else 0
  have hm : Measurable T :=
    Measurable.ite (measurableSet_le (B 0).joint measurable_const) measurable_const measurable_const
  have hb (p) : ‖T p‖ ≤ 1 := by unfold T; split <;> simp
  let U := fun p : (ℕ → Velocity) × Velocity => T (firstLabels 0 p.1,p.2)
  have hu : Measurable U :=
    hm.comp (((measurable_firstLabels 0).comp measurable_fst).prodMk measurable_snd)
  have hi (j : ℕ) : Integrable (fun p => U p * forecast B j p) (S.μ.prod volume) :=
    (forecast_int S B j).bdd_mul hu.aestronglyMeasurable ⟨1,fun _ => hb _⟩
  have h₀ := ((forecast_expected S B 0).mono
    ((forecast_meas B 0).min measurable_const)
    (fun p => le_min (forecast_nonneg B 0 p) hδ) (fun _ => min_le_left _ _)).integrable
  have he : (∫ p, U p * forecast B n p ∂S.μ.prod volume) =
      ∫ p, U p * forecast B 0 p ∂S.μ.prod volume :=
    forecast_martingale S B hm hb (Nat.zero_le n)
  have hh : Expected (S.μ.prod volume) (fun p => min (forecast B 0 p) δ +
      (U p * forecast B n p - U p * forecast B 0 p)) (smallMass S B δ) := by
    refine ⟨h₀.add'' ((hi n).sub' (hi 0)),?_⟩
    rw [integral_add h₀ ((hi n).sub' (hi 0)),integral_sub (hi n) (hi 0),he,sub_self,add_zero]
    exact le_rfl
  refine hh.mono ((forecast_meas B n).min measurable_const)
    (fun p => le_min (forecast_nonneg B n p) hδ) fun p => ?_
  have hU : U p = if forecast B 0 p ≤ δ then 1 else 0 := rfl
  rw [hU]
  split_ifs with h
  · rw [min_eq_left h,one_mul,one_mul]
    linarith only [min_le_left (forecast B n p) δ]
  rw [min_eq_right (le_of_not_ge h),zero_mul,zero_mul,sub_zero,add_zero]
  exact min_le_right _ _

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
