import FengWangKac.BoltzmannHSLwzDeFinetti

/-! # Information and moment budgets for a single conditional velocity -/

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

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

/-- A nonnegative one-site density with weak Fisher and superquadratic moment
control. Vacuum and merely measurable representatives are allowed. -/
structure Site (g : Velocity → ℝ) (I δ : ℝ) : Prop where
  density : Density g
  level : 0 ≤ I
  fisher : ParticleFisherBound (tensorDensity (N := 1) g) I
  moment : Integrable (fun v => bracket v ^ (2+δ) * g v)

def siteCost (g : Velocity → ℝ) (I δ : ℝ) :=
  1 + I^2 + ∫ v, bracket v ^ (2+δ) * g v

def siteGap (f g : Velocity → ℝ) :=
  ‖bulk g - bulk f‖ + |LongTime.kinetic g - LongTime.kinetic f| + Relaxation.defect g

theorem siteGap_nonneg (f g : Velocity → ℝ) : 0 ≤ siteGap f g :=
  add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _)

theorem Site.moment_nonneg (hg : Site g₁ I δ) (v : Velocity) :
    0 ≤ bracket v ^ (2+δ) * g₁ v :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (hg.density.nonneg v)

theorem Site.level_le (hg : Site g₁ I δ) : 1 + I^2 ≤ siteCost g₁ I δ :=
  le_add_of_nonneg_right (integral_nonneg hg.moment_nonneg)

theorem Site.one_le (hg : Site g₁ I δ) : 1 ≤ siteCost g₁ I δ :=
  (le_add_of_nonneg_right (sq_nonneg I)).trans hg.level_le

theorem Site.moment_le (hg : Site g₁ I δ) :
    Expected volume (fun v => bracket v ^ (2+δ) * g₁ v) (siteCost g₁ I δ) :=
  ⟨hg.moment,le_add_of_nonneg_left (by positivity)⟩

theorem one_cubic : ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Velocity → ℝ) (I : ℝ),
    Density g → 0 ≤ I → ParticleFisherBound (tensorDensity (N := 1) g) I →
    Expected volume (fun v => g v ^ 3) (M*(1+I^2)^3) := by
  obtain ⟨C,hC,hs⟩ := smooth_law
  refine ⟨sobolevFactor^6 * (C/4)^3,by positivity,fun g I hg hI hj => ?_⟩
  obtain ⟨q,ht,hq⟩ := hs g I hg hI hj
  have hd (n : ℕ) : Density (q n) := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hq n
    exact Density.of_slice h
  obtain ⟨φ,_,hφ⟩ := extract_ae (fun n => (hd n).integrable) hg.integrable ht
  refine expected_limit (V := fun n v => q (φ n) v ^ 3) (fun n => ?_)
    (fun n v => pow_nonneg ((hd _).nonneg _) _) (hφ.mono fun _ hx => hx.pow 3)
  obtain ⟨_,_,_,_,_,h,he⟩ := hq (φ n)
  have hc : Expected volume (fun v => q (φ n) v ^ 3) (Fisher.cubicCap (q (φ n))) :=
    cubic_of_energy h ⟨amplitude_energy_int h,le_rfl⟩
  exact hc.trans ((Uniform.cubic_cap he).trans_eq (by ring))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
