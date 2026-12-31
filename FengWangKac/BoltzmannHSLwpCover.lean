import FengWangKac.BoltzmannHSLwpUniform

/-! # Total variation compactness from smoothed convergence and energy tightness -/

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

open Metric Sums
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {R' : ℝ}

theorem Chain.moment_bound (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    Expected volume (fun V => FengWangKac.energy V * block Z k n t V)
      (k*(1+moment f₀)) := by
  obtain ⟨hi,he⟩ := hz.energy h hn hk ht
  have hf := hz.member hn hk ht
  simp_rw [FengWangKac.energy_eq,add_mul]
  refine ⟨(hf.integrable.const_mul _).add'' hi,?_⟩
  rw [integral_add (hf.integrable.const_mul _) hi,integral_const_mul,hf.mass,he]
  exact le_of_eq (by ring)

theorem FisherLaw.local_gap (hf : FisherLaw F I) (hg : FisherLaw G I)
    (he : Expected volume (fun V => FengWangKac.energy V * F V) K)
    (he' : Expected volume (fun V => FengWangKac.energy V * G V) K)
    (hr : 0 < R') {m : ℕ} (_hδ : 0 < δ)
    (hu : ∀ V ∈ closedBall (0:Configuration n) R',
      |particleMollify m F V - particleMollify m G V| ≤ δ) :
    (∫ V, |F V - G V|) ≤
      (scale m * (n*I) + scale m * (n*I)) +
      ((R'^2)⁻¹ * (K+K) + δ * volume.real (closedBall (0:Configuration n) R')) := by
  classical
  let S := closedBall (0:Configuration n) R'
  have h₁ : Expected volume (fun V => |particleMollify m F V - F V|) (scale m*(n*I)) :=
    ⟨((particleMollify_integrable hf.integrable _).sub hf.integrable).abs,hf.approximation _⟩
  have h₂ : Expected volume (fun V => |particleMollify m G V - G V|) (scale m*(n*I)) :=
    ⟨((particleMollify_integrable hg.integrable _).sub hg.integrable).abs,hg.approximation _⟩
  have h₃ := (he.add he').scale (show 0 ≤ (R'^2)⁻¹ by positivity)
  have h₄ : Expected volume (S.indicator (fun _ => δ)) (δ * volume.real S) := by
    refine ⟨(integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall,?_⟩
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_comm]
  have hx := (h₁.add h₂).add (h₃.add h₄)
  refine (integral_mono_ae (hf.integrable.sub hg.integrable).abs hx.integrable ?_).trans hx.le
  filter_upwards [hf.nonneg,hg.nonneg] with V hp hq
  have hp' := norm_sq_le_energy V
  have hE : 0 ≤ FengWangKac.energy V := (sq_nonneg _).trans hp'
  rw [Set.indicator_apply,Pi.sub_apply]
  split_ifs with hV
  · have ha := abs_sub_le (F V) (particleMollify m F V) (G V)
    rw [abs_sub_comm (F V) (particleMollify m F V)] at ha
    have h₅ : 0 ≤ (R'^2)⁻¹ * (FengWangKac.energy V * F V + FengWangKac.energy V * G V) :=
      by positivity
    linarith only [ha,hu V hV,h₅,abs_sub_le (particleMollify m F V) (particleMollify m G V) (G V)]
  · have hlt : R' < ‖V‖ := by simpa [S,mem_closedBall] using hV
    have h₅ : F V + G V ≤ (R'^2)⁻¹ * (FengWangKac.energy V * F V + FengWangKac.energy V * G V) := by
      rw [le_inv_mul_iff₀ (by positivity),← mul_add]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hr.le hlt.le 2).trans hp') (add_nonneg hp hq)
    have h₆ : |F V - G V| ≤ F V + G V := by
      rw [abs_le]
      constructor <;> linarith
    linarith only [h₅,h₆,abs_nonneg (particleMollify m F V-F V),
      abs_nonneg (particleMollify m G V-G V)]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
