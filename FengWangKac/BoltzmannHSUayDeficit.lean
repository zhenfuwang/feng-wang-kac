import FengWangKac.BoltzmannHSUayPair

/-! # The positive mass difference and its testing deficit -/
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

def positiveMass (f h : Velocity → ℝ) := ∫ v, max 0 (f v - h v)

def deficit (f h ψ : Velocity → ℝ) (v : Velocity) :=
  max 0 (f v - h v) - ψ v * (f v - h v)

theorem positiveMass_int (hf : Density f) (hh : Density h) :
    Integrable (fun v => max 0 (f v - h v)) :=
  hf.integrable.mono' ((measurable_const.max
    (hf.measurable.sub hh.measurable)).aestronglyMeasurable) (ae_of_all _ fun _ =>
      (Real.norm_of_nonneg (le_max_left _ _)).le.trans
        (max_le (hf.nonneg _) (sub_le_self _ (hh.nonneg _))))

theorem positiveMass_range (hf : Density f) (hh : Density h) :
    positiveMass f h ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun _ => le_max_left _ _),
    (integral_mono (positiveMass_int hf hh) hf.integrable fun _ =>
      max_le (hf.nonneg _) (sub_le_self _ (hh.nonneg _))).trans_eq hf.mass⟩

theorem distance_positiveMass (hf : Density f) (hh : Density h) :
    velocityL1 f h = 2 * positiveMass f h := by
  rw [positiveMass,← integral_const_mul]
  have he : (fun v => |f v - h v|) =
      fun v => 2 * max 0 (f v-h v) - (f v-h v) := by
    funext v
    rcases le_total 0 (f v-h v) with h|h
    · rw [abs_of_nonneg h,max_eq_right h]
      ring
    rw [abs_of_nonpos h,max_eq_left h]
    ring
  rw [velocityL1,he,integral_sub ((positiveMass_int hf hh).const_mul _)
    (hf.integrable.sub' hh.integrable),integral_sub hf.integrable hh.integrable,
    hf.mass,hh.mass,sub_self,sub_zero]

theorem distance_densities (hf : Density f) (hh : Density h) :
    velocityL1 f h ≤ 2 := by
  rw [distance_positiveMass hf hh]
  exact mul_le_of_le_one_right (by norm_num) (positiveMass_range hf hh).2

theorem deficit_int (hf : Density f) (hh : Density h) (ha : UnitTest ψ) :
    Integrable (deficit f h ψ) :=
  (positiveMass_int hf hh).sub' (ha.integrable (hf.integrable.sub' hh.integrable))

theorem deficit_nn (ha : UnitTest ψ) (f h : Velocity → ℝ) (v : Velocity) :
    0 ≤ deficit f h ψ v := by
  rw [deficit,sub_nonneg]
  rcases le_total 0 (f v-h v) with he|he
  · exact (mul_le_of_le_one_left he (ha.range _).2).trans (le_max_right _ _)
  exact (mul_nonpos_of_nonneg_of_nonpos (ha.range _).1 he).trans (le_max_left _ _)

theorem deficit_le (hf : Density f) (hh : Density h) (ha : UnitTest ψ) :
    (∫ v, deficit f h ψ v) ≤ velocityL1 f h := by
  refine integral_mono (deficit_int hf hh ha) (density_difference hf hh).integrable fun v => ?_
  rw [deficit]
  rcases le_total 0 (f v-h v) with he|he
  · rw [max_eq_right he,abs_of_nonneg he]
    exact sub_le_self _ (mul_nonneg (ha.range _).1 he)
  rw [max_eq_left he,abs_of_nonpos he,zero_sub,neg_le_neg_iff]
  simpa using mul_le_mul_of_nonpos_right (ha.range v).2 he

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
