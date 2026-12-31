import FengWangKac.BoltzmannHSLxbCompact

/-! # Sequential compactness for weak one-velocity Fisher laws -/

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

variable {F₂ : ℕ → Configuration k → ℝ}
open TopologicalSpace Metric

theorem Site.one (hg : Site g₁ I δ) (hb : siteCost g₁ I δ ≤ M) :
    FisherLaw (tensorDensity (N := 1) g₁) M := by
  have hM : I ≤ M := by nlinarith only [hg.level_le.trans hb,sq_nonneg (I-1)]
  refine one_law hg.density (hg.level.trans hM) ?_
  intro i X hx hk
  exact (hg.fisher i X hx hk).trans (mul_le_mul_of_nonneg_right hM (sqrt_nonneg _))

theorem Site.energy (hg : Site g₁ I δ) (hb : siteCost g₁ I δ ≤ M) (hδ : 0 < δ) :
    Expected volume (fun V : Configuration 1 => FengWangKac.energy V * tensorDensity g₁ V) M := by
  let D v := bracket v^(2:ℕ) * g₁ v
  have he : Expected volume D M := by
    refine (hg.moment_le.trans hb).mono
      ((show Measurable (fun v => bracket v ^ 2) by simp only [bracket_sq]; fun_prop).mul
        hg.density.measurable)
      (fun v => mul_nonneg (sq_nonneg _) (hg.density.nonneg _)) ?_
    intro v
    refine mul_le_mul_of_nonneg_right ?_ (hg.density.nonneg v)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) (by linarith)
  have hh : (fun V : Configuration 1 => FengWangKac.energy V * tensorDensity g₁ V) =
      D ∘ single.symm := by
    funext V
    obtain ⟨v,rfl⟩ := single.surjective V
    rw [Function.comp_apply,MeasurableEquiv.symm_apply_apply,single_product,
      FengWangKac.energy,Fin.sum_univ_one]
    rfl
  rw [hh]
  have hp := single_preserving.symm single
  exact ⟨hp.integrable_comp_of_integrable he.integrable,(hp.integral_comp' D).trans_le he.le⟩

theorem one_variation (f g : Velocity → ℝ) :
    variation (tensorDensity (N := 1) f) (tensorDensity g) = velocityL1 f g := by
  rw [variation,← single_preserving.integral_comp']
  simp only [single_product,velocityL1]

theorem site_cauchy (hδ : 0 < δ) (hg : ∀ n, Site (seq n) (J₀ n) δ)
    (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => Viscosity.embed (seq (φ n))) := by
  obtain ⟨φ,hφ,hh⟩ := variation_compact (fun n => (hg n).one (hb n))
    (fun n => (hg n).energy (hb n) hδ)
  refine ⟨φ,hφ,Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hh ε hε
  refine ⟨N,fun n hn k hk => ?_⟩
  have hi (n) := (hg (φ n)).density.integrable
  have ht := hN n hn k hk
  rw [dist_embed (tensorDensity_integrable (hi n)) (tensorDensity_integrable (hi k)),
    one_variation] at ht
  rwa [Viscosity.dist_embed (hi n) (hi k)]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
