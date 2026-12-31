import FengWangKac.BoltzmannHSUaxReference

/-! # An elementary signed-particle estimate for the bounded angular transition -/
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
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

theorem pairStep_meas (W : Rate) (hm : Measurable ψ) :
    Measurable (pairStep W ψ) :=
  ((W.measurable.mul (impact_meas hm)).stronglyMeasurable.integral_prod_right'
    (ν := surface)).measurable

theorem impact_int (hw : W.pair.Bounded R) (ha : UnitTest ψ) (p : Pair) :
    Integrable (fun σ => W (p,σ) * impact ψ (p,σ)) surface := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  have hm : Measurable (fun σ => impact ψ (p,σ)) :=
    (impact_meas ha.meas).comp measurable_prodMk_left
  exact (hi.bdd_mul hm.aestronglyMeasurable ⟨1,fun σ => impact_bound ha (p,σ)⟩).congr
    (ae_of_all _ fun σ => mul_comm _ _)

theorem pairStep_bound (hw : W.pair.Bounded R) (ha : UnitTest ψ) (p : Pair) :
    ‖pairStep W ψ p‖ ≤ R := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun σ => ?_)).trans (hw.bound p)
  rw [norm_mul,Real.norm_of_nonneg (W.nonneg _)]
  exact mul_le_of_le_one_right (W.nonneg _) (impact_bound ha _)

theorem point_kato (hw : W.pair.Bounded R) (ha : UnitTest ψ) (p : Pair) (x : ℝ) :
    x * pairStep W ψ p ≤ R * (max 0 x - ψ p.1 * x) := by
  have hn (z : Velocity) : 0 ≤ max 0 x - ψ z * x := by
    rcases le_total 0 x with hx|hx
    · exact sub_nonneg.mpr ((mul_le_of_le_one_left hx (ha.range _).2).trans (le_max_right _ _))
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (ha.range _).1 hx).trans
      (le_max_left _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.bound p) (hn _))
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  change x * (∫ σ, W (p,σ) * impact ψ (p,σ) ∂surface) ≤
    (∫ σ, W (p,σ) ∂surface) * (max 0 x - ψ p.1 * x)
  rw [← integral_const_mul,← integral_mul_const]
  refine integral_mono ((impact_int hw ha p).const_mul x)
    (hi.mul_const _) (fun σ => ?_)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (W.nonneg _)
  simp only [impact,before]
  linarith only [hn (after (p,σ)).1]

theorem pairStep_int (hw : W.pair.Bounded R) (ha : UnitTest ψ)
    (hi : Integrable f) (hj : Integrable h) :
    Integrable (fun p => product f h p * pairStep W ψ p) := by
  have hp : Integrable (product f h) := hi.mul_prod hj
  exact (hp.bdd_mul (pairStep_meas W ha.meas).aestronglyMeasurable
    ⟨R,pairStep_bound hw ha⟩).congr (ae_of_all _ fun _ => mul_comm _ _)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
