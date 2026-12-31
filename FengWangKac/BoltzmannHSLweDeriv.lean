import FengWangKac.BoltzmannHSLweMotion

/-! # Directional derivatives of shell samples in the continuous-function norm -/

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

variable {Y : Displacement n}

theorem point_derivative (i j : Fin n) {f : ℝ → Configuration n} {g q : ℝ → Velocity}
    (hf : HasDerivAt f V t) (hg : HasDerivAt g v t) (hq : HasDerivAt q w t) :
    HasDerivAt (fun s => point i j (f s) (g s) (q s)) (point i j V v w) t := by
  rw [hasDerivAt_pi] at hf ⊢
  intro m
  simp only [point,replacePair,assemble]
  split_ifs
  · exact hg.add (hq.const_smul ((2:ℝ)⁻¹))
  · exact hg.sub (hq.const_smul ((2:ℝ)⁻¹))
  exact hf m

theorem position_derivative (i j : Fin n) (V : Configuration n) (u : Velocity)
    (r : ℝ) (Y : Displacement n) (v : Velocity) :
    HasDerivAt (fun s => point i j (V+s • Y.1) (u+s • Y.2.1)
      ((r+s*Y.2.2.1) • turning Y.2.2.2 s v)) (move i j r Y v) 0 := by
  refine point_derivative i j ?_ ?_ ?_
  · simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Y.1).const_add V
  · simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Y.2.1).const_add u
  have hd : HasDerivAt (fun s => turning Y.2.2.2 s v)
      (cross Y.2.2.2 (turning Y.2.2.2 0 v)) 0 := LocalCap.flow_deriv _ _ _
  rw [add_comm (Y.2.2.1 • v)]
  simpa only [one_mul,zero_mul,add_zero,turning_zero] using
    (((hasDerivAt_id' (0:ℝ)).mul_const Y.2.2.1).const_add r).smul hd

theorem sample_derivative (hf : ContDiff ℝ 2 F) (i j : Fin n) (V : Configuration n)
    (u : Velocity) (r : ℝ) (Y : Displacement n) :
    HasDerivAt (fun s => sample i j hf.continuous (motion V u r Y s))
      (vary i j hf V u r Y) 0 := by
  let Z := fun s => sample i j hf.continuous (motion V u r Y s)
  have hd : DifferentiableAt ℝ Z 0 :=
    ((sample_smooth i j hf).differentiable (by norm_num) _).comp 0 (motion_diff V u r Y)
  have he : deriv Z 0 = vary i j hf V u r Y := by
    ext e
    have hh := (ContinuousMap.evalCLM ℝ (M := ℝ) e).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
    have hw := (position_derivative i j V u r Y e)
    have hu := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hw)
    simp only [zero_smul,zero_mul,add_zero,turning_zero] at hu
    exact hh.unique hu
  rw [← he]
  exact hd.hasDerivAt

end ParticleFI
end FengWangKac.Boltzmann
