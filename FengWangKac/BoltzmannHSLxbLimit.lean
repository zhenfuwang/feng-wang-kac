import FengWangKac.BoltzmannHSLxbOne

/-! # Identification of a strong site limit and its weak Fisher bound -/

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

structure SiteLimit (seq : ℕ → Velocity → ℝ) (g : Velocity → ℝ) (M : ℝ) : Prop where
  law : Density g
  level : 0 ≤ M
  fisher : ParticleFisherBound (tensorDensity (N := 1) g) M
  strong : Tendsto (fun n => velocityL1 (seq n) g) atTop (𝓝 0)
  pointwise : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (g v))

theorem site_compactness (hδ : 0 < δ) (hg : ∀ n, Site (seq n) (J₀ n) δ)
    (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, SiteLimit (seq ∘ φ) f M := by
  obtain ⟨φ,hφ,hc⟩ := site_cauchy hδ hg hb
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  have hd (n : ℕ) := (hg (φ n)).density
  have hi (n : ℕ) := (hd n).integrable
  have hY' := L1.integrable_coeFn Y
  have ht : Tendsto (fun n => velocityL1 (seq (φ n)) Y) atTop (𝓝 0) :=
    (Viscosity.embed_tendsto hi hY').mp (by rw [Viscosity.recover]; exact hY)
  obtain ⟨ψ,hψ,hp⟩ := extract_ae hi hY' ht
  let f := fun v => max 0 (Y v)
  have he : f =ᵐ[volume] Y :=
    hp.mono fun v hv => max_eq_right (ge_of_tendsto' hv (fun n => (hd (ψ n)).nonneg v))
  have hf : Density f :=
    ⟨measurable_const.max (Lp.stronglyMeasurable Y).measurable,fun _ => le_max_left _ _,
      hY'.congr he.symm,(integral_congr_ae he).trans (mass_one_limit hd hY' ht)⟩
  have hl : Tendsto (fun n => velocityL1 (seq (φ (ψ n))) f) atTop (𝓝 0) := by
    refine (ht.comp hψ.tendsto_atTop).congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards [he] with v hv
    rw [hv]
  have hh : Converges (fun n => tensorDensity (N := 1) (seq (φ (ψ n))))
      (tensorDensity f) M := by
    refine ⟨Eventually.of_forall fun n => (hg _).one (hb _),tensorDensity_integrable hf.integrable,?_⟩
    simpa only [one_variation] using hl
  refine ⟨φ ∘ ψ,hφ.comp hψ,f,hf,hh.closed.level,hh.closed.fisher,hl,?_⟩
  filter_upwards [hp,he] with v hv hh
  rw [hh]
  exact hv

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
