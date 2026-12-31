import FengWangKac.BoltzmannHSLwdGap

/-! # Coupled radial and angular Fisher comparison -/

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

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

theorem angular_comparison (hb : First b) (hgap : SphereGap b Λ) (hΛ : 0 ≤ Λ)
    (ht : 0 < τ) (hg : Positive g) (hf : Positive f)
    (hΨ : ContDiff ℝ 2 Ψ) (he : ∀ v, Ψ (-v) = Ψ v)
    (hψ : ∀ e : Direction, exp (Ψ e) = g e)
    (hX : ∀ k e, slope hg (X₀ k) e = Fisher.angular Ψ e k)
    (hv : ∀ k, Variation b τ 0 g (X₀ k) f (Y₀ k)) :
    (∑ k, scalarFI g (X₀ k)) + τ * (2*Λ * charge b g) ≤ ∑ k, scalarFI f (Y₀ k) := by
  have hc := excess_gap hb hgap hΛ hg (hv 0).regular hΨ he hψ hX fun k => (hv k).slope
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc ht.le)).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => scalar_comparison hb hg hf (hv k)

/-- The loss \( (\gamma/r)^2/2 \) and gain \(2\Lambda/r^2\) are measured
against exactly the same spherical mismatch. -/
theorem relative_comparison (hb : First b) (hgap : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ)
    (ht : 0 < τ) (hr : 0 < r) (hg : Positive g) (hf : Positive f)
    (hΨ : ContDiff ℝ 2 Ψ) (he : ∀ v, Ψ (-v) = Ψ v)
    (hψ : ∀ e : Direction, exp (Ψ e) = g e)
    (hX : ∀ k e, slope hg (X₀ k) e = Fisher.angular Ψ e k)
    (hv : ∀ k, Variation b τ 0 g (X₀ k) f (Y₀ k))
    (hd : Variation b τ (γ/r) g x₀ f y₀) :
    scalarFI g x₀ + (r^2)⁻¹ * (∑ k, scalarFI g (X₀ k)) ≤
      scalarFI f y₀ + (r^2)⁻¹ * (∑ k, scalarFI f (Y₀ k)) := by
  have ha := angular_comparison hb hgap (by linarith only [hγ,sq_nonneg γ]) ht hg hf
    hΨ he hψ hX hv
  have hs : (γ/r)^2 / 2 ≤ (r^2)⁻¹ * (2*Λ) := by
    rw [div_pow]
    field_simp
    linarith only [hγ]
  linarith only [radial_comparison hb ht hg hf hd,
    mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (sq_nonneg r)),
    mul_le_mul_of_nonneg_left hs (mul_nonneg ht.le (charge_nonneg b hg))]

end ParticleFI
end FengWangKac.Boltzmann
