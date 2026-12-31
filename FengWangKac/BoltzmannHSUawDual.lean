import FengWangKac.BoltzmannHSUavBalance

/-! # Adjunction of spreading and pulling for signed integrable functions -/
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

theorem Smoothing.product_int (hg : Smoothing g K 1) (hm : Measurable h)
    (hi : Integrable h) :
    Integrable (fun p : Pair => g (p.1-p.2)*h p.2) (volume.prod volume) := by
  have hp : Measurable (fun p : Pair => g (p.1-p.2)*h p.2) :=
    (hg.smooth.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd)
  refine (integrable_prod_iff' hp.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun v => ?_,hi.norm.congr (ae_of_all _ fun v => ?_)⟩
  · exact (hg.int.comp_sub_right v).mul_const (h v)
  simp only [norm_mul,Real.norm_of_nonneg (hg.range _).1,integral_mul_const,
    sub_eq_add_neg,integral_add_right_eq_self,hg.mass,one_mul]

theorem Smoothing.spread_int (hg : Smoothing g K 1) (hm : Measurable h)
    (hi : Integrable h) : Integrable (spread g h) :=
  (hg.product_int hm hi).integral_prod_left

theorem Smoothing.transfer (hg : Smoothing g K 1) (ha : UnitTest ϕ)
    (hm : Measurable h) (hi : Integrable h) :
    (∫ v, pull g ϕ v * h v) = ∫ y, ϕ y * spread g h y := by
  have hj : Integrable (fun p : Pair => ϕ p.1 * (g (p.1-p.2)*h p.2))
      (volume.prod volume) :=
    (hg.product_int hm hi).bdd_mul (ha.meas.comp measurable_fst).aestronglyMeasurable
      ⟨1,fun p => (Real.norm_of_nonneg (ha.range _).1).le.trans (ha.range _).2⟩
  have he := (integral_prod _ hj).symm.trans (integral_prod_symm _ hj)
  simp only [spread,pull,← integral_mul_const,← integral_const_mul]
  simpa only [mul_assoc] using he.symm

theorem Smoothing.normalized (hg : Smoothing g K 1) (hh : Density h) :
    Density (spread g h) := by
  refine ⟨hg.spread_meas hh.measurable,fun y => (hg.spread_range hh y).1,
    hg.spread_int hh.measurable hh.integrable,?_⟩
  have he := hg.transfer (ϕ := fun _ => 1)
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ hh.measurable hh.integrable
  simpa only [pull,one_mul,sub_eq_add_neg,integral_add_right_eq_self,hg.mass,hh.mass]
    using he.symm

theorem UnitTest.integrable (ha : UnitTest ϕ) (hi : Integrable h) :
    Integrable (fun v => ϕ v * h v) :=
  hi.bdd_mul ha.meas.aestronglyMeasurable ⟨1,fun v =>
    (Real.norm_of_nonneg (ha.range v).1).le.trans (ha.range v).2⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
