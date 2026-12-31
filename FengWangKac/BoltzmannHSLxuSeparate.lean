import FengWangKac.BoltzmannHSLxuCountable

/-! # Observable convergence and separation in the density class -/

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

variable {σ : ℕ → ℕ}

theorem scalar_limit (hf : Density f) (p : Observable)
    (hb : ∀ n, (P₁ (σ n)).K = R ∧ (P₁ (σ n)).M = R)
    (ht : ∀ v, Tendsto (fun n => (P₁ (σ n)).ψ v) atTop (𝓝 (p.ψ v))) :
    Tendsto (fun n => scalar (P₁ (σ n)).ψ f) atTop (𝓝 (scalar p.ψ f)) := by
  refine tendsto_integral_of_dominated_convergence (fun v => R * f v)
    (fun n => ((P₁ (σ n)).int hf).aestronglyMeasurable) (hf.integrable.const_mul _)
    (fun n => ?_) (.of_forall fun v => (ht v).mul_const _)
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (hf.nonneg _)]
  exact mul_le_mul_of_nonneg_right (((P₁ (σ n)).bound v).trans_eq (hb n).2) (hf.nonneg _)

theorem CompleteList.all (hP : CompleteList P₁) (hf : Density f) (hg : Density g)
    (h : ∀ n, scalar (P₁ n).ψ f = scalar (P₁ n).ψ g) (p : Observable) :
    scalar p.ψ f = scalar p.ψ g := by
  obtain ⟨R,σ,hb,ht⟩ := hP p
  exact tendsto_nhds_unique ((scalar_limit hf p hb ht).congr (fun n => h (σ n)))
    (scalar_limit hg p hb ht)

theorem shifted_observable (hp : TestBound ψ K) :
    SmoothProbe (fun v => ψ v + K) K (K+K) := by
  have hc := hp.smooth.add (contDiff_const (c := K))
  refine ⟨⟨hc.continuous.measurable,hp.nonneg,fun v w => ?_⟩,hc,fun v => ?_⟩
  · rw [add_sub_add_right_eq_sub,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hp.smooth.differentiable (by norm_num) z)
      (fun z _ => hp.first z) (convex_univ) (mem_univ _) (mem_univ _)
  have hh := hp.value v
  rw [Real.norm_eq_abs,abs_le] at hh
  exact ⟨by linarith,by linarith⟩

theorem shifted_scalar (hp : TestBound ψ K) (hf : Density f) :
    scalar (fun v => ψ v + K) f = scalar ψ f + K := by
  have hi : Integrable (fun v => ψ v*f v) :=
    hf.integrable.bdd_mul hp.smooth.continuous.measurable.aestronglyMeasurable
      ⟨K,hp.value⟩
  simp only [scalar,add_mul]
  rw [integral_add hi (hf.integrable.const_mul _), integral_const_mul,hf.mass,mul_one]

theorem CompleteList.separate (hP : CompleteList P₁) (hf : Density f) (hg : Density g)
    (h : ∀ n, scalar (P₁ n).ψ f = scalar (P₁ n).ψ g) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf.integrable.locallyIntegrable
    hg.integrable.locallyIntegrable fun ψ hψ hc => ?_
  obtain ⟨K,hk⟩ := test_bound (hψ.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))) hc
  have hh := hP.all hf hg h ⟨_,_,_,shifted_observable hk⟩
  change scalar (fun v => ψ v + K) f = scalar (fun v => ψ v + K) g at hh
  rw [shifted_scalar hk hf,shifted_scalar hk hg] at hh
  exact add_right_cancel hh

end Transport
end FengWangKac.Boltzmann
