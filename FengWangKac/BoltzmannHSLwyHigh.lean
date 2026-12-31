import FengWangKac.BoltzmannHSLwyConvex

/-! # Uniform control of high predictive densities by the mean Fisher bound -/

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

theorem forecast_nonneg (B : ∀ n, Conditional A₁ I n) (n : ℕ)
    (p : (ℕ → Velocity) × Velocity) : 0 ≤ forecast B n p :=
  (predict_density B n p.1).nonneg p.2

theorem forecast_meas (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    Measurable (forecast B n) := predict_meas B n

theorem forecast_expected (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    Expected (S.μ.prod volume) (forecast B n) 1 :=
  ⟨forecast_int S B n,(forecast_mass S B n).le⟩

theorem law_high_tail (hf : Density f₁) (hc : OneCost f₁ K) (hK : 0 ≤ K)
    (hl : TestBound (particleBump (N := 1) m) L) :
    Expected volume (fun v => f₁ v - min (f₁ v) L) (scale m * (1+K)) := by
  have hj := hc.fisher hK
  have hu := (one_law hf (sqrt_nonneg K) hj).smoothed_le hl
  have hh : Expected volume (fun v => |mollifyOne m f₁ v - f₁ v|) (scale m * √K) :=
    ⟨((mollifyOne_int hf m).sub hf.integrable).abs,mollifyOne_gap hf (sqrt_nonneg K) hj m⟩
  have hs : √K ≤ 1 + K := by nlinarith only [sq_sqrt hK,sq_nonneg (√K - 1),hK]
  have h₀ : 0 ≤ scale m := by unfold scale; positivity
  refine (hh.trans (mul_le_mul_of_nonneg_left hs h₀)).mono
    (hf.measurable.sub (hf.measurable.min measurable_const))
    (fun v => sub_nonneg.mpr (min_le_left _ _)) (fun v => ?_)
  rcases le_total (f₁ v) L with h|h
  · rw [min_eq_left h,sub_self]
    exact abs_nonneg _
  rw [min_eq_right h]
  have ha : mollifyOne m f₁ v ≤ L := (le_abs_self _).trans (hu (single v))
  linarith only [ha,neg_le_abs (mollifyOne m f₁ v - f₁ v)]

theorem forecast_high (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hl : TestBound (particleBump (N := 1) m) L) (n : ℕ) :
    Expected (S.μ.prod volume) (fun p => forecast B n p - min (forecast B n p) L)
      (scale m * (1+I^2)) := by
  obtain ⟨J,hJ,he,hb⟩ := predict_cost S B n
  have hm := forecast_meas B n
  have hi := ((forecast_expected S B n).mono (hm.sub (hm.min measurable_const))
    (fun p => sub_nonneg.mpr (min_le_left _ L))
    (fun p => sub_le_self _ (le_min (forecast_nonneg B n p) hl.nonneg))).integrable
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  have hh := ((Expected.const S.μ 1).add he).scale (show 0 ≤ scale m by unfold scale; positivity)
  refine (integral_mono_ae hi.integral_prod_left hh.integrable ?_).trans hh.le
  exact hb.mono fun x hx => (law_high_tail (predict_density B n x) hx.2 hx.1 hl).le

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
