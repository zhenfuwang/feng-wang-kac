import FengWangKac.BoltzmannHSLweRegular

/-! # Moving collision shells and their tangent vectors -/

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

/-- A simultaneous displacement of spectators, center, radius, and direction.
The last entry generates a one-parameter group of rotations. -/
abbrev Displacement (n : ℕ) := Configuration n × Velocity × ℝ × Velocity

def location (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) (v : Velocity) :=
  point i j V u (r • v)

def move (i j : Fin n) (r : ℝ) (Y : Displacement n) (v : Velocity) :=
  point i j Y.1 Y.2.1 (Y.2.2.1 • v + r • cross Y.2.2.2 v)

theorem location_smooth (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ)
    {m : WithTop ℕ∞} : ContDiff ℝ m (location i j V u r) :=
  point_smooth i j contDiff_const contDiff_const (contDiff_const.smul contDiff_id)

theorem move_smooth (i j : Fin n) (r : ℝ) (Y : Displacement n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (move i j r Y) :=
  point_smooth i j contDiff_const contDiff_const
    ((contDiff_const.smul contDiff_id).add
      (contDiff_const.smul (LocalCap.twist Y.2.2.2).contDiff))

theorem variation_smooth (hf : ContDiff ℝ 2 F) (i j : Fin n)
    (V : Configuration n) (u : Velocity) (r : ℝ) (Y : Displacement n) :
    ContDiff ℝ 1 (fun v => fderiv ℝ F (location i j V u r v) (move i j r Y v)) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).comp
    (location_smooth i j V u r)).clm_apply (move_smooth i j r Y)

def vary (i j : Fin n) (hf : ContDiff ℝ 2 F) (V : Configuration n) (u : Velocity)
    (r : ℝ) (Y : Displacement n) : SphereFunction :=
  ⟨fun v => fderiv ℝ F (location i j V u r v) (move i j r Y v),
    (variation_smooth hf i j V u r Y).continuous.comp continuous_subtype_val⟩

theorem vary_apply (i j : Fin n) (hf : ContDiff ℝ 2 F) (V : Configuration n) (u : Velocity)
    (r : ℝ) (Y : Displacement n) (e : Direction) :
    vary i j hf V u r Y e = fderiv ℝ F (location i j V u r e) (move i j r Y e) := rfl

theorem vary_regular (hf : ContDiff ℝ 2 F) (i j : Fin n)
    (V : Configuration n) (u : Velocity) (r : ℝ) (Y : Displacement n) :
    Regular (vary i j hf V u r Y) :=
  regular_of_extension (variation_smooth hf i j V u r Y) (fun _ => rfl)

def turning (ξ : Velocity) (t : ℝ) := frameMap (LocalCap.flow ξ t)

def motion (V : Configuration n) (u : Velocity) (r : ℝ) (Y : Displacement n)
    (s : ℝ) : Parameters n :=
  (V + s • Y.1, u + s • Y.2.1, r + s * Y.2.2.1,
    (turning Y.2.2.2 s).toContinuousLinearEquiv.toContinuousLinearMap)

theorem turning_zero (ξ : Velocity) (v : Velocity) : turning ξ 0 v = v := by
  change NormedSpace.exp ℝ ((0:ℝ) • LocalCap.twist ξ) v = v
  have hz : (0:ℝ) • LocalCap.twist ξ = (0:VelocityEnd) := by
    ext z
    simp
  rw [hz,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]

theorem motion_zero (V : Configuration n) (u : Velocity) (r : ℝ) (Y : Displacement n) :
    motion V u r Y 0 = (V,u,r,1) := by
  have hz : (turning Y.2.2.2 0).toContinuousLinearEquiv.toContinuousLinearMap =
      (1:VelocityEnd) := ContinuousLinearMap.ext (turning_zero _)
  simp only [motion,hz,zero_smul,zero_mul,add_zero]

theorem motion_diff (V : Configuration n) (u : Velocity) (r : ℝ) (Y : Displacement n) :
    DifferentiableAt ℝ (motion V u r Y) 0 := by
  have hR : DifferentiableAt ℝ
      (fun t => (turning Y.2.2.2 t).toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
    (hasDerivAt_exp_smul_const' (LocalCap.twist Y.2.2.2) 0).differentiableAt
  unfold motion
  exact DifferentiableAt.prodMk (by fun_prop)
    (DifferentiableAt.prodMk (by fun_prop) (DifferentiableAt.prodMk (by fun_prop) hR))

end ParticleFI
end FengWangKac.Boltzmann
