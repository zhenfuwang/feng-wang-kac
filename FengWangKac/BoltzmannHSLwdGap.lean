import FengWangKac.BoltzmannHSLwdRadial

/-! # The spherical gap controls the full radial error -/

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

theorem norm_coordinates (v : Velocity) : ‖v‖^2 = ∑ k, (v k)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem excess_sum (b : Angular) (hg : Positive g) (hψ : ∀ e : Direction, exp (Ψ e) = g e)
    (hX : ∀ k e, slope hg (X₀ k) e = Fisher.angular Ψ e k) (z : Directions) :
    ∑ k, excess b 0 hg (X₀ k) z = b (dot z.1 z.2) * (2 * iterated Ψ z) := by
  simp only [excess_zero,iterated,hψ,hX,norm_coordinates,PiLp.sub_apply,← Finset.mul_sum]
  ring

theorem circle_real {J : Directions → ℝ} (b : Angular)
    (hi : Integrable (fun z : Directions => b (dot z.1 z.2) * J z) directions)
    (hn : ∀ z, 0 ≤ J z) :
    ENNReal.ofReal (∫ z, b (dot z.1 z.2) * J z ∂directions) = Fisher.circle b J := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
    mul_nonneg (b.nonneg _) (hn z))]
  exact lintegral_congr fun z => ENNReal.ofReal_mul (b.nonneg _)

theorem excess_gap (hb : First b) (hgap : SphereGap b Λ) (hΛ : 0 ≤ Λ) (hg : Positive g)
    (hr : Regular g) (hΨ : ContDiff ℝ 2 Ψ) (he : ∀ v, Ψ (-v) = Ψ v)
    (hψ : ∀ e : Direction, exp (Ψ e) = g e)
    (hX : ∀ k e, slope hg (X₀ k) e = Fisher.angular Ψ e k)
    (hx : ∀ k, Regular (X₀ k)) :
    2*Λ * charge b g ≤ ∑ k, ∫ z, excess b 0 hg (X₀ k) z ∂directions := by
  have hi (k) := excess_integrable hb hg hr (hx k) 0
  have heq := excess_sum b hg hψ hX
  have hI : Integrable (fun z => b (dot z.1 z.2) * (2 * iterated Ψ z)) directions :=
    (integrable_finset_sum Finset.univ (fun k _ => hi k)).congr (ae_of_all _ heq)
  have hN (z : Directions) : 0 ≤ 2 * iterated Ψ z := by unfold iterated; positivity
  have h₁ : (fun z : Directions => mismatch (g z.1) (g z.2)) = contrast Ψ := by
    ext z
    simp only [contrast,hψ]
  have hC : ENNReal.ofReal (charge b g) = Fisher.circle b (contrast Ψ) := by
    have h := circle_real b (charge_int hb hg hr)
      (J := fun z => mismatch (g z.1) (g z.2)) (fun z => mismatch_pos (hg _) (hg _))
    exact h.trans (congrArg (Fisher.circle b) h₁)
  rw [← integral_finset_sum Finset.univ (fun k _ => hi k)]
  simp_rw [heq]
  apply (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z => mul_nonneg (b.nonneg _) (hN z))).mp
  rw [circle_real b hI hN,ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hΛ),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),circle_mul _ (by norm_num : (0:ℝ) ≤ 2),
    hC,mul_assoc]
  exact mul_le_mul_left' (hgap Ψ hΨ he) _

end ParticleFI
end FengWangKac.Boltzmann
