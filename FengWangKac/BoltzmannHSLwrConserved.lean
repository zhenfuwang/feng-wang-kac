import FengWangKac.BoltzmannHSLwrUniform

/-! # Additive momentum and energy tests in finite marginals -/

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

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

variable {S : Velocity → ℝ} {A₁ : Velocity × ℝ → ℝ}

theorem coord_weight2 (i : Fin n) (V : Configuration n) :
    1 + ‖V i‖^2 ≤ weight2 V :=
  add_le_add le_rfl (Finset.single_le_sum (fun j _ => sq_nonneg ‖V j‖) (Finset.mem_univ i))

theorem Chain.additive (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (i : Fin n) (hs : Measurable S) (hK : 0 ≤ K)
    (hp : ∀ v, ‖S v‖ ≤ K * (1+‖v‖^2)) (hi : Integrable (fun v => S v * f₀ v))
    (ha : Measurable A₁) (he : ∀ n (V : Configuration n), (∑ j, S (V j)) = A₁ (momentumEnergy V)) :
    (∫ V, S (V i) * Z n t V) = ∫ v, S v * f₀ v := by
  have hf := hz.full_law hn ht
  have hv : Integrable (fun V => Z n t V * S (V i)) := by
    simp_rw [mul_comm (Z n t _)]
    exact weighted_test_int hf (hz.fourth_total h hn ht).integrable
      (hs.comp (measurable_pi_apply i))
      (fun V => (hp _).trans (mul_le_mul_of_nonneg_left (coord_weight2 i V) hK))
  have hh := (sum_marginal (hz.symmetric hn ht) hv).2
  simp only [marginalMean,mul_comm (Z n t _)] at hh
  obtain ⟨_,_,hw⟩ := hz.equation
  have hx := (hw _ hn).law t ht
  have hy := tensorDensity_integrable (N := n) hz.density.integrable
  have hy' := ae_of_all volume fun V : Configuration n => (tensorDensity_pos hz.density.pos V).le
  have hm (i : Fin n) := tensorDensity_coordinate hz.density.integrable hz.density.mass hi i
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  rw [← hh]
  simp_rw [he]
  rw [← integral_momentumEnergyLaw hf.integrable hf.nonneg ha,hx.joint,
    integral_momentumEnergyLaw hy hy' ha]
  simp_rw [← he,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => (hm i).1)]
  simp [fun i => (hm i).2]

theorem Chain.block_additive (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t)
    (i : Fin k) (hs : Measurable S) (hK : 0 ≤ K)
    (hp : ∀ v, ‖S v‖ ≤ K * (1+‖v‖^2)) (hi : Integrable (fun v => S v * f₀ v))
    (ha : Measurable A₁) (he : ∀ n (V : Configuration n), (∑ j, S (V j)) = A₁ (momentumEnergy V)) :
    (∫ V, S (V i) * block Z k n t V) = ∫ v, S v * f₀ v := by
  rw [block,dif_pos hk]
  obtain ⟨_,he'⟩ := selection_test hz.density (hz.entropy _ hn t ht) (hz.symmetric hn ht)
    hk (Fin.castLEEmb hk) (hs.comp (measurable_pi_apply i))
  exact he'.symm.trans (hz.additive h hn ht (Fin.castLEEmb hk i) hs hK hp hi ha he)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
