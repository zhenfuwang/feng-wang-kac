import FengWangKac.BoltzmannHSLxdMoments

/-! # An affine one-site entropy inequality with an arbitrarily small information coefficient -/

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

open Relaxation

theorem site_affine (hf : LogSlice f₁ c C₀ a A₀ L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Velocity → ℝ) (I : ℝ), Site g I δ →
      velocityEntropy g (equilibriumDensity f₁) ≤ ε * siteCost g I δ + K * siteGap f₁ g := by
  by_contra! h
  choose g J hs hv using fun n : ℕ => h (n+1) (by positivity)
  obtain ⟨M,hM,hm⟩ := site_growth_upper hδ (half_pos hε) (heat_pos hf) (bulk f₁)
  have h₁ (n : ℕ) :
      ε/2 * siteCost (g n) (J n) δ + (n+1) * siteGap f₁ (g n) < M := by
    have hh := hm (g n) (J n) (hs n)
    unfold equilibriumDensity at hv
    linarith only [hh,hv n]
  have h₂ (n : ℕ) : siteCost (g n) (J n) δ ≤ M / (ε/2) := by
    rw [le_div_iff₀' (half_pos hε)]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (siteGap_nonneg _ _))) (h₁ n).le
  have h₃ : Tendsto (fun n => siteGap f₁ (g n)) atTop (𝓝 0) := by
    have ht : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h₄ := ht.mul_const M
    rw [zero_mul] at h₄
    refine squeeze_zero (fun n => siteGap_nonneg _ _) (fun n => ?_) h₄
    rw [scale,one_div,le_inv_mul_iff₀ (by positivity)]
    exact (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le
      (zero_le_one.trans (hs n).one_le))).trans (h₁ n).le
  obtain ⟨φ,hφ,q,hq⟩ := site_compactness hδ hs h₂
  have ht := hq.entropy_zero hf hδ (J₀ := J ∘ φ) (fun _ => hs _) (fun _ => h₂ _)
    (h₃.comp hφ.tendsto_atTop)
  refine hε.not_ge (ge_of_tendsto' ht fun n => ?_)
  exact (le_mul_of_one_le_right hε.le (hs (φ n)).one_le).trans
    ((le_add_of_nonneg_right (mul_nonneg (by positivity) (siteGap_nonneg _ _))).trans
      (hv (φ n)).le)

/-- The entropy of one conditional velocity is bounded by an arbitrarily small
multiple of its Fisher and superquadratic moment budgets plus a finite multiple
of its errors in momentum, energy and collision balance. The constants are
independent of the conditional law and of the particle count. -/
theorem one_site (hf : LogSlice f₁ c C₀ a A₀ L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Velocity → ℝ) (I : ℝ), Density g → 0 ≤ I →
      ParticleFisherBound (tensorDensity (N := 1) g) I →
      Integrable (fun v => bracket v^(2+δ) * g v) →
      velocityEntropy g (equilibriumDensity f₁) ≤
        ε * (1 + I^2 + ∫ v, bracket v^(2+δ) * g v) +
        K * (‖bulk g - bulk f₁‖ + |LongTime.kinetic g - LongTime.kinetic f₁| + defect g) := by
  obtain ⟨K,hK,h⟩ := site_affine hf hδ hε
  exact ⟨K,hK,fun g I hg hi hj hm => h g I ⟨hg,hi,hj,hm⟩⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
