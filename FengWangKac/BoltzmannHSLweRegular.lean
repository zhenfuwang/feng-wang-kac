import FengWangKac.BoltzmannHSLwcIdentify
import FengWangKac.BoltzmannHSLwdRelative
import FengWangKac.BoltzmannHSLzFlow
import FengWangKac.ParticleCalculus

/-! # Lipschitz bounds from smooth ambient extensions -/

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

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

theorem regular_of_extension (hΨ : ContDiff ℝ 1 Ψ) (he : ∀ e : Direction, Ψ e = f e) :
    Regular f := by
  have hd := hΨ.continuous_fderiv le_rfl
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Velocity) 1).exists_bound_of_continuousOn
    hd.continuousOn
  have hm (e : Direction) : (e:Velocity) ∈ Metric.closedBall (0:Velocity) 1 := by
    simp [Metric.mem_closedBall]
  refine ⟨K,(norm_nonneg _).trans (hK _ (hm pole)),fun e d => ?_⟩
  rw [← he e,← he d]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hΨ.differentiable le_rfl x) hK (hm d) (hm e)

theorem Regular.const_add (hr : Regular f) (a : ℝ) :
    Regular (ContinuousMap.const _ a + f) := by
  obtain ⟨L,hL⟩ := hr
  refine ⟨L,hL.1,fun e d => ?_⟩
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,add_sub_add_left_eq_sub]
  exact hL.2 _ _

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (f-g) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  refine ⟨L+K,add_nonneg hL.1 hK.1,fun e d => ?_⟩
  simp only [ContinuousMap.sub_apply]
  rw [show f e - g e - (f d - g d) = (f e - f d) - (g e - g d) by ring,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hL.2 e d) (hK.2 e d))

theorem Regular.smul (hf : Regular f) (a : ℝ) : Regular (a • f) := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨‖a‖*L,mul_nonneg (norm_nonneg _) hL.1,fun e d => ?_⟩
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.2 e d) (norm_nonneg _)

theorem section_regular (hf : ContDiff ℝ 2 F) (i j : Fin n) (V : Configuration n)
    (u : Velocity) (r : ℝ) : Regular (sectionOf i j hf.continuous V u r) := by
  exact regular_of_extension (Ψ := fun z => F (point i j V u (r • z)))
    ((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (point_smooth i j contDiff_const contDiff_const (contDiff_const.smul contDiff_id)))
    (fun _ => rfl)

theorem variation_of_step (hb : First b) (ht : 0 < τ)
    (hg : Regular g) (hf : Regular f) (hx : Regular x₀) (hy : Regular y₀)
    (hu : fullStep b τ f = g)
    (hv : fullStep b τ (y₀ - α • (f-g)) = x₀) (a : ℝ) :
    Variation b τ α (ContinuousMap.const _ a + g) x₀
      (ContinuousMap.const _ a + f) y₀ := by
  obtain ⟨L,hL⟩ := hf
  have h : ∀ e, g e + τ * drift b g e = f e := by
    intro e
    rw [← hu]
    exact full_equation hb ht hL e
  obtain ⟨M,hM⟩ := hy.sub ((Regular.smul (Regular.sub ⟨L,hL⟩ hg) α))
  have he (e : Direction) := full_equation hb ht hM e
  have hd (e : Direction) : drift b (ContinuousMap.const Direction a + g : SphereFunction) e = drift b g e := by
    simp only [drift,ContinuousMap.add_apply,ContinuousMap.const_apply,add_sub_add_left_eq_sub]
  refine ⟨hg.const_add a,hx,fun e => ?_,fun e => ?_⟩
  · rw [hd,ContinuousMap.add_apply,ContinuousMap.add_apply,ContinuousMap.const_apply,add_assoc,h]
  have hh := he e
  rw [hv,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply] at hh
  rw [hd]
  linarith only [hh,congrArg (α * ·) (h e)]

end ParticleFI
end FengWangKac.Boltzmann
