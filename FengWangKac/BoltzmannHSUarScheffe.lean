import FengWangKac.BoltzmannHSUarTime

/-! # Scheffé convergence for regularized hierarchy marginals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
theorem total_variation_limit {G : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : Integrable F μ) (hm : (∫ ξ, F ξ ∂μ) = 1) (hn : ∀ ξ, 0 ≤ F ξ)
    (hg : ∀ i, Integrable (G i) μ) (he : ∀ i, (∫ ξ, G i ξ ∂μ) = 1)
    (hp : ∀ i ξ, 0 ≤ G i ξ) (ht : ∀ᵐ ξ ∂μ, Tendsto (fun i => G i ξ) atTop (𝓝 (F ξ))) :
    Tendsto (fun i => ∫ ξ, |G i ξ - F ξ| ∂μ) atTop (𝓝 0) := by
  let Y := fun i ξ => min (G i ξ) (F ξ)
  have hs : Tendsto (fun i => ∫ ξ, Y i ξ ∂μ) atTop (𝓝 1) := by
    rw [← hm]
    refine tendsto_integral_of_dominated_convergence _ (fun i =>
      ((hg i).aestronglyMeasurable.inf hf.aestronglyMeasurable)) hf
      (fun i => ae_of_all _ fun ξ => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hp i ξ) (hn ξ))]
      exact min_le_right _ _
    filter_upwards [ht] with ξ hξ
    simpa using hξ.min (tendsto_const_nhds (x := F ξ))
  have hh := (hs.const_mul 2).const_sub 2
  norm_num at hh
  refine hh.congr (fun i => ?_)
  have hy : Integrable (Y i) μ := (hg i).inf hf
  have h : (fun ξ => |G i ξ - F ξ|) = fun ξ => G i ξ + F ξ - 2*Y i ξ := by
    funext ξ
    unfold Y
    rcases le_total (G i ξ) (F ξ) with hξ|hξ
    · rw [min_eq_left hξ,abs_of_nonpos (sub_nonpos.mpr hξ)]
      ring
    rw [min_eq_right hξ,abs_of_nonneg (sub_nonneg.mpr hξ)]
    ring
  rw [h,integral_sub ((hg i).add'' hf) (hy.const_mul 2),
    integral_add (hg i) hf,integral_const_mul,he,hm]
  ring

theorem smooth_tendsto (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hs : ∀ i, 0 ≤ r₁ i) (ht : 0 ≤ t) (hl : Tendsto r₁ atTop (𝓝 t))
    (k m : ℕ) :
    Tendsto (fun i => variation (particleMollify m (U₀ k (r₁ i)))
      (particleMollify m (U₀ k t))) atTop (𝓝 0) :=
  total_variation_limit (particleMollify_integrable (hu.law k _ ht).integrable m)
    (mollified_mass (hu.law k _ ht) m) (mollified_nn (hu.law k _ ht) m)
    (fun i => particleMollify_integrable (hu.law k _ (hs i)).integrable m)
    (fun i => mollified_mass (hu.law k _ (hs i)) m)
    (fun i => mollified_nn (hu.law k _ (hs i)) m)
    (ae_of_all _ (mollified_time hu hb hγ hs ht hl m))

theorem smooth_transfer (hf : FisherLaw P₀ I) (hg : FisherLaw Q₀ I) (m : ℕ) :
    variation P₀ Q₀ ≤ 2 * (ParticleFI.scale m * (k*I)) +
      variation (particleMollify m P₀) (particleMollify m Q₀) := by
  have hi := particleMollify_integrable hf.integrable m
  have hj := particleMollify_integrable hg.integrable m
  rw [← Marginal.dist_embed hf.integrable hg.integrable,← Marginal.dist_embed hi hj]
  refine (dist_triangle4 _ (Marginal.embed (particleMollify m P₀))
    (Marginal.embed (particleMollify m Q₀)) _).trans ?_
  rw [dist_comm (Marginal.embed P₀),Marginal.dist_embed hi hf.integrable,Marginal.dist_embed hj hg.integrable]
  linarith only [show variation (particleMollify m P₀) P₀ ≤ _ from hf.approximation m,
    show variation (particleMollify m Q₀) Q₀ ≤ _ from hg.approximation m]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
