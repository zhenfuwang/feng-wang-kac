import FengWangKac.BoltzmannHSLxcEquilibrium

/-! # Vanishing one-site defects imply the thermal moment identities in the limit -/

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

theorem siteGap_limit (ht : Tendsto (fun n => siteGap f₁ (seq n)) atTop (𝓝 0)) :
    Tendsto (fun n => bulk (seq n)) atTop (𝓝 (bulk f₁)) ∧
    Tendsto (fun n => LongTime.kinetic (seq n)) atTop (𝓝 (LongTime.kinetic f₁)) ∧
    Tendsto (fun n => defect (seq n)) atTop (𝓝 0) := by
  have hb (n) := norm_nonneg (bulk (seq n) - bulk f₁)
  have hk (n) := abs_nonneg (LongTime.kinetic (seq n) - LongTime.kinetic f₁)
  have hd (n) := defect_nonneg (seq n)
  unfold siteGap at ht
  refine ⟨?_,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_eq_norm]
    exact squeeze_zero hb (fun n => by linarith only [hk n,hd n]) ht
  · rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [Real.dist_eq]
    exact squeeze_zero hk (fun n => by linarith only [hb n,hd n]) ht
  exact squeeze_zero hd (fun n => le_add_of_nonneg_left (add_nonneg (hb n) (hk n))) ht

theorem SiteLimit.matches (hl : SiteLimit seq g₁ M)
    (hf : LogSlice f₁ c C₀ a A₀ L) (hδ : 0 < δ)
    (hg : ∀ n, Site (seq n) (J₀ n) δ) (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M)
    (ht : Tendsto (fun n => siteGap f₁ (seq n)) atTop (𝓝 0)) :
    g₁ =ᵐ[volume] equilibriumDensity f₁ := by
  obtain ⟨hu,hv,hd⟩ := siteGap_limit ht
  obtain ⟨hi,hk⟩ := site_test_limit hδ hg hb hl.law hl.pointwise energy_test
  have hh : SecondLaw g₁ := ⟨hl.law,hi⟩
  have hz := tendsto_nhds_unique
    (site_defect_limit (fun n => (hg n).density) hl.law hl.strong) hd
  have hs := matching_totals hf
  refine hh.matches hl.level hl.fisher hz (heat_pos hf)
    ⟨hl.law.mass.trans (hf.density.mass.symm.trans hs.mass),fun z => ?_,
      (tendsto_nhds_unique hk hv).trans hs.energy⟩
  have h₁ := (site_test_limit hδ hg hb hl.law hl.pointwise (momentum_test z)).2
  have h₂ := hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
  refine Eq.trans (tendsto_nhds_unique h₁ ?_)
    ((totals_project (totals hf) z).symm.trans (hs.momentum z))
  exact h₂.congr' (Eventually.of_forall fun n =>
    (totals_project ((hg n).second hδ).totals z).symm)

theorem SiteLimit.entropy_zero (hl : SiteLimit seq g₁ M)
    (hf : LogSlice f₁ c C₀ a A₀ L) (hδ : 0 < δ)
    (hg : ∀ n, Site (seq n) (J₀ n) δ) (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M)
    (ht : Tendsto (fun n => siteGap f₁ (seq n)) atTop (𝓝 0)) :
    Tendsto (fun n => velocityEntropy (seq n) (equilibriumDensity f₁)) atTop (𝓝 0) := by
  have he := hl.matches hf hδ hg hb ht
  have hh : velocityEntropy g₁ (equilibriumDensity f₁) = 0 := by
    rw [velocityEntropy]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he] with v hv
    simp only [hv,div_self ((thermal_density (heat_pos hf) (bulk f₁)).pos v).ne',
      log_one,mul_zero,Pi.zero_apply,equilibriumDensity]
  rw [← hh]
  exact site_entropy_limit hδ (heat_pos hf) (bulk f₁) hg hb hl.law hl.pointwise

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
