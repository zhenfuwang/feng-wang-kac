import FengWangKac.BoltzmannHSLwyLow

/-! # A bounded increasing sequence of energies estimates the clipped square gaps -/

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

def clipEnergy (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (L : ℝ) (n : ℕ) :=
  ∫ p, clippedSquare L (forecast B n p) ∂S.μ.prod volume

theorem clipEnergy_bound (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hL : 0 ≤ L) (n : ℕ) :
    Expected (S.μ.prod volume) (fun p => clippedSquare L (forecast B n p)) (2*L) := by
  have hm := forecast_meas B n
  refine (((forecast_expected S B n).scale (show 0 ≤ 2*L by positivity)).trans
    (mul_one _).le).mono ?_ (fun p => (clippedSquare_range (forecast_nonneg B n p) hL).1)
    fun p => (clippedSquare_range (forecast_nonneg B n p) hL).2
  unfold clippedSquare
  fun_prop

theorem clipEnergy_gap (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hL : 0 ≤ L) (h : k ≤ n) :
    Expected (S.μ.prod volume) (fun p => (min (forecast B n p) L - min (forecast B k p) L)^2)
      (clipEnergy S B L n - clipEnergy S B L k) := by
  let T := fun p => min (Function.uncurry (B k).kernel p) L
  have hm : Measurable T := (B k).joint.min measurable_const
  have hb (p : Configuration k × Velocity) : ‖T p‖ ≤ L := by
    rw [Real.norm_of_nonneg (show 0 ≤ T p from le_min ((B k).density p.1 |>.nonneg p.2) hL)]
    exact min_le_right _ _
  let U p := min (forecast B k p) L
  have hu : Measurable U := (forecast_meas B k).min measurable_const
  have hi (j : ℕ) : Integrable (fun p => U p * forecast B j p) (S.μ.prod volume) :=
    (forecast_int S B j).bdd_mul hu.aestronglyMeasurable ⟨L,fun p => hb (firstLabels k p.1,p.2)⟩
  have he : (∫ p, U p * forecast B n p ∂S.μ.prod volume) =
      ∫ p, U p * forecast B k p ∂S.μ.prod volume :=
    forecast_martingale S B hm hb h
  have h₁ := (clipEnergy_bound S B hL n).integrable
  have h₂ := (clipEnergy_bound S B hL k).integrable
  let D p := clippedSquare L (forecast B n p) - clippedSquare L (forecast B k p) -
    2 * (U p * forecast B n p - U p * forecast B k p)
  have hd : Expected (S.μ.prod volume) D (clipEnergy S B L n - clipEnergy S B L k) := by
    refine ⟨(h₁.sub' h₂).sub (((hi n).sub' (hi k)).const_mul 2),?_⟩
    unfold D
    rw [integral_sub (h₁.sub' h₂) (((hi n).sub' (hi k)).const_mul 2),integral_sub h₁ h₂,
      integral_const_mul,integral_sub (hi n) (hi k),he,sub_self,mul_zero,sub_zero]
    exact le_rfl
  exact hd.mono ((((forecast_meas B n).min measurable_const).sub hu).pow_const _)
    (fun _ => sq_nonneg _) (fun _ => clippedSquare_deficit _ _ _)

theorem clipEnergy_monotone (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hL : 0 ≤ L) : Monotone (clipEnergy S B L) := by
  intro k n h
  exact sub_nonneg.mp ((integral_nonneg (fun _ => sq_nonneg _)).trans
    (clipEnergy_gap S B hL h).le)

theorem clipEnergy_limit (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hL : 0 ≤ L) : Tendsto (clipEnergy S B L) atTop (𝓝 (⨆ n, clipEnergy S B L n)) :=
  tendsto_atTop_ciSup (clipEnergy_monotone S B hL)
    ⟨2*L,by rintro _ ⟨n,rfl⟩; exact (clipEnergy_bound S B hL n).le⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
