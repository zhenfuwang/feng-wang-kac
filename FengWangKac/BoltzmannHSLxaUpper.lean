import FengWangKac.BoltzmannHSLxaPrice

/-! # Thermal entropy growth under integral Fisher and velocity moment bounds -/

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

theorem site_growth (hδ : 0 < δ) (hε : 0 < ε) (hT : 0 < T₀) (w : Velocity) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Velocity → ℝ) (I : ℝ), Site g I δ →
      Expected volume (fun v => |g v * log (g v / thermal T₀ w v)|)
        (K + ε * siteCost g I δ) := by
  obtain ⟨M,hM,hm⟩ := site_budget
  obtain ⟨D,hD,hd⟩ := thermal_price hδ (div_pos hε hM) hT w
  refine ⟨D * (1+1),by positivity,fun g I hg => ?_⟩
  have ht : Expected volume (thermal T₀ w) 1 :=
    ⟨(thermal_density hT w).integrable,(thermal_density hT w).mass.le⟩
  have he : Expected volume g 1 := ⟨hg.density.integrable,hg.density.mass.le⟩
  have hh := ((he.add ht).scale hD).add ((hm g I δ hg).scale (div_pos hε hM).le)
  rw [← mul_assoc,div_mul_cancel₀ _ hM.ne'] at hh
  exact hh.mono
    (hg.density.measurable.mul (hg.density.measurable.div (continuous_thermal _ _).measurable).log).abs
    (fun _ => abs_nonneg _) (fun v => hd v _ (hg.density.nonneg v))

theorem Site.entropy_integrable (hg : Site g₁ I δ) (hδ : 0 < δ) (hT : 0 < T₀) (w : Velocity) :
    Integrable (fun v => g₁ v * log (g₁ v / thermal T₀ w v)) := by
  obtain ⟨_,_,h⟩ := site_growth hδ one_pos hT w
  exact (h g₁ I hg).integrable.mono'
    (hg.density.measurable.mul
      (hg.density.measurable.div (continuous_thermal _ _).measurable).log).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem site_growth_upper (hδ : 0 < δ) (hε : 0 < ε) (hT : 0 < T₀) (w : Velocity) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Velocity → ℝ) (I : ℝ), Site g I δ →
      velocityEntropy g (thermal T₀ w) ≤ K + ε * siteCost g I δ := by
  obtain ⟨K,hK,h⟩ := site_growth hδ hε hT w
  refine ⟨K,hK,fun g I hg => ?_⟩
  exact (integral_mono (hg.entropy_integrable hδ hT w) (h g I hg).integrable
    fun _ => le_abs_self _).trans (h g I hg).le

theorem one_site_safe (hf : LogSlice f₁ c C₀ a A₀ L) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Velocity → ℝ) (I : ℝ), Density g → 0 ≤ I →
      ParticleFisherBound (tensorDensity (N := 1) g) I →
      Integrable (fun v => bracket v^(2+δ) * g v) →
      velocityEntropy g (equilibriumDensity f₁) ≤
        K * (1 + I^2 + ∫ v, bracket v^(2+δ) * g v) := by
  obtain ⟨K,hK,h⟩ := site_growth_upper hδ one_pos (heat_pos hf) (bulk f₁)
  refine ⟨K+1,by positivity,fun g I hg hI hj hm => ?_⟩
  have hh : Site g I δ := ⟨hg,hI,hj,hm⟩
  refine (h g I hh).trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hK hh.one_le) le_rfl

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
