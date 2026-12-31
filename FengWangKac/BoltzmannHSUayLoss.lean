import FengWangKac.BoltzmannHSUayKato
import FengWangKac.BoltzmannHSUayScalar

/-! # The transfer of the testing deficit to smoothed densities -/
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

def regularError (M τ : ℝ) (f : Velocity → ℝ) := ∫ y, regularization M τ (f y)

def spreadError (g f : Velocity → ℝ) := velocityL1 (spread g f) f

theorem regular_int (hM : 0 < M) (hl : 0 < τ) (hf : Density f) :
    Integrable (fun y => regularization M τ (f y)) :=
  (hf.integrable.const_mul 2).mono'
    ((regularization_cont _ _).measurable.comp hf.measurable).aestronglyMeasurable
    (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (regularization_range hM hl (hf.nonneg y)).1).le.trans
        (regularization_range hM hl (hf.nonneg y)).2)

theorem regular_range (hM : 0 < M) (hl : 0 < τ) (hf : Density f) :
    regularError M τ f ∈ Icc (0:ℝ) 2 := by
  refine ⟨integral_nonneg fun y => (regularization_range hM hl (hf.nonneg y)).1,?_⟩
  exact (integral_mono (regular_int hM hl hf) (hf.integrable.const_mul 2)
    (fun y => (regularization_range hM hl (hf.nonneg y)).2)).trans_eq (by
      rw [integral_const_mul,hf.mass,mul_one])

theorem Smoothing.pull_sub (hg : Smoothing g K 1) (ha : UnitTest ϕ)
    (hf : Density f) (hh : Density h) :
    (∫ v, pull g ϕ v * (f v - h v)) = ∫ y, ϕ y * (spread g f y - spread g h y) := by
  have hu := hg.unit ha
  simp only [mul_sub]
  rw [integral_sub (hu.integrable hf.integrable) (hu.integrable hh.integrable),
    hg.transfer ha hf.measurable hf.integrable,hg.transfer ha hh.measurable hh.integrable,
    integral_sub (ha.integrable (hg.normalized hf).integrable)
      (ha.integrable (hg.normalized hh).integrable)]

theorem Smoothing.deficit_control (hg : Smoothing g K 1)
    (hM : 0 < M) (hl : 0 < τ) (hf : Density f) (hh : Density h) :
    (∫ v, deficit f h (selected g f h M τ) v) ≤
      regularError M τ f + spreadError g h + spreadError g f := by
  have ha := hg.selector_unit hf.measurable hh.measurable M τ
  have hu := hg.unit ha
  have hs := hg.normalized hh
  have hr := hg.normalized hf
  have hj := ha.integrable (hr.integrable.sub' hs.integrable)
  have hi := (regular_int hM hl hf).add'' (density_difference hs hh).integrable
  unfold deficit selected
  rw [integral_sub (positiveMass_int hf hh) (hu.integrable (hf.integrable.sub' hh.integrable)),
    hg.pull_sub ha hf hh,← integral_sub (positiveMass_int hf hh) hj]
  unfold regularError spreadError velocityL1
  rw [← integral_add (regular_int hM hl hf) (density_difference hs hh).integrable,
    ← integral_add hi (density_difference hr hf).integrable]
  refine integral_mono ((positiveMass_int hf hh).sub' hj)
    (hi.add'' (density_difference hr hf).integrable) (fun v => ?_)
  have h₁ := active_error hM hl (hf.nonneg v) (h v) (hs.nonneg v)
  have h₂ : selector g f h M τ v * (f v - spread g f v) ≤ |spread g f v - f v| := by
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (ha.range v).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (ha.range v).2)
  unfold selector at h₂ ⊢
  linarith only [h₁,h₂]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
