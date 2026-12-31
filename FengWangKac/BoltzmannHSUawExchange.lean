import FengWangKac.BoltzmannHSUawJoint

/-! # The conditional form of the regularized time derivative -/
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

theorem Localizer.direction_eq (hg : Localizer g K L) (hs : Smoothing g L 1)
    (Λ₀ : DeFinetti Y I) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 < M) (hl : 0 < τ) (hf : Density f)
    (hm : Measurable q₀') (hi : Integrable q₀') :
    Integrable (fun ξ => conditional g f (Λ₀.f ξ) q₀' (full b γ) M τ) Λ₀.μ ∧
    direction Λ₀ g (full b γ) M τ f q₀' =
      ∫ ξ, conditional g f (Λ₀.f ξ) q₀' (full b γ) M τ ∂Λ₀.μ := by
  let X (z : Velocity × Sample) := referenceTerm g f (Λ₀.f z.2) q₀' M τ z.1
  let Z (z : Velocity × Sample) := responseTerm g f (Λ₀.f z.2) (full b γ) M τ z.1
  have hx : Integrable X (volume.prod Λ₀.μ) := hg.referenceTerm_int Λ₀ M τ hf.measurable hm hi
  have hz : Integrable Z (volume.prod Λ₀.μ) := hg.responseTerm_int Λ₀ hb hγ hM hl hf
  have he : (fun ξ => (∫ y, X (y,ξ)) - ∫ y, Z (y,ξ)) =ᵐ[Λ₀.μ]
      fun ξ => conditional g f (Λ₀.f ξ) q₀' (full b γ) M τ := by
    obtain ⟨J,_,_,hJ⟩ := Λ₀.fisher
    filter_upwards [hJ] with ξ hξ
    have hh := Λ₀.density ξ
    have ha := hs.selector_unit hf.measurable hh.measurable M τ
    have he := hg.flow_pull hs ha (hs.selector_integrable hf hh hM hl) hh hb hγ
      (inverse_rough hh hξ.2) (sq_nonneg _)
    exact congrArg (fun z => (∫ y, X (y,ξ)) - z) he
  refine ⟨(hx.integral_prod_right.sub' hz.integral_prod_right).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub hx.integral_prod_right hz.integral_prod_right,
    ← integral_prod_symm _ hx,← integral_prod_symm _ hz,integral_prod _ hx,integral_prod _ hz,
    ← integral_sub hx.integral_prod_left hz.integral_prod_left]
  simp only [X,Z,referenceTerm,integral_const_mul,direction,drift,average,response]
  rfl

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
