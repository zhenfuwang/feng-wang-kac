import FengWangKac.BoltzmannHSLxuSeparate

/-! # Recovery in total variation from finitely many readings on a bounded sublevel -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {seq : ℕ → Velocity → ℝ}

theorem scalar_velocity (p : Observable) (hp : ∀ n, Density (seq n))
    (hf : Density f) (hs : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0)) :
    Tendsto (fun n => scalar p.ψ (seq n)) atTop (𝓝 (scalar p.ψ f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => p.compare (hp n) hf)
    (by simpa only [mul_zero] using hs.const_mul p.M)

theorem two_limits {A B : ℕ → Control} (ha : ∀ n, (A n).cost ≤ R)
    (hb : ∀ n, (B n).cost ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f g,
      SiteLimit (fun n => (A (σ n)).f) f R ∧ SiteLimit (fun n => (B (σ n)).f) g R := by
  obtain ⟨φ,hφ,f,hf⟩ := site_compactness zero_lt_two (fun n => (A n).site) ha
  obtain ⟨ψ,hψ,g,hg⟩ := site_compactness zero_lt_two (fun n => (B (φ n)).site) (fun n => hb (φ n))
  exact ⟨φ ∘ ψ,hφ.comp hψ,f,g,
    ⟨hf.law,hf.level,hf.fisher,hf.strong.comp hψ.tendsto_atTop,
      hf.pointwise.mono (fun _ hv => hv.comp hψ.tendsto_atTop)⟩,hg⟩

/-- On each compact sublevel, testing finitely many observables to some
positive tolerance already detects any fixed total variation discrepancy. -/
theorem CompleteList.detect (hP : CompleteList P₁) (R : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Control, a.cost ≤ R → b.cost ≤ R →
      (∀ i ≤ m, ‖scalar (P₁ i).ψ a.f - scalar (P₁ i).ψ b.f‖ ≤ δ) →
      velocityL1 a.f b.f ≤ ε := by
  by_contra! hn
  choose A B hA hB hclose hfar using fun m => hn m _ (fraction_range m).1
  obtain ⟨σ,hσ,f,g,hf,hg⟩ := two_limits hA hB
  have h₁ n := (A (σ n)).site.density
  have h₂ n := (B (σ n)).site.density
  have he : f =ᵐ[volume] g := by
    refine hP.separate hf.law hg.law fun i => ?_
    have hu := (scalar_velocity (P₁ i) h₁ hf.law hf.strong).sub
      (scalar_velocity (P₁ i) h₂ hg.law hg.strong)
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto hu.norm (fraction_limit.comp hσ.tendsto_atTop) ?_) (norm_nonneg _)))
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact hclose _ i hn
  have ha := (Viscosity.embed_tendsto (fun n => (h₁ n).integrable)
    hf.law.integrable).mpr hf.strong
  have hb := (Viscosity.embed_tendsto (fun n => (h₂ n).integrable)
    hg.law.integrable).mpr hg.strong
  have hx : Viscosity.embed f = Viscosity.embed g :=
    Lp.ext ((ae_embed hf.law.integrable).trans (he.trans (ae_embed hg.law.integrable).symm))
  have ht := ha.dist hb
  rw [hx,dist_self] at ht
  have hu := ge_of_tendsto' ht (fun n => by
    rw [Viscosity.dist_embed (h₁ n).integrable (h₂ n).integrable]
    exact (hfar (σ n)).le)
  exact hε.not_ge hu

end Transport
end FengWangKac.Boltzmann
