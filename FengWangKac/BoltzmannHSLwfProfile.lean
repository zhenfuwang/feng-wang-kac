import FengWangKac.BoltzmannHSLwfEven

/-! # Collisional rotation derivative of the logarithmic profile -/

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

theorem profile_action (hf : ContDiff ℝ 2 F) (ha : 0 < a) (hn : ∀ V, 0 ≤ F V)
    (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) (v w : Velocity) :
    fderiv ℝ (profile i j F a V u r) v w =
      fderiv ℝ F (location i j V u r v) (point i j 0 0 (r • w)) /
        (a + F (location i j V u r v)) := by
  have hw : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hd : HasDerivAt (fun t : ℝ => location i j V u r (v+t • w))
      (point i j 0 0 (r • w)) 0 :=
    point_derivative i j (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hw.const_smul r)
  have h₁ := (((profile_smooth hf ha hn i j V u r).differentiable
    (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hw)
  have h₂ := (((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hd).const_add a)
  simp only [zero_smul,add_zero] at h₁ h₂
  have h₃ := h₂.log (add_pos_of_pos_of_nonneg ha (hn _)).ne'
  simp only [Function.comp_apply,zero_smul,add_zero] at h₃
  exact h₁.unique h₃

theorem angular_action (Ψ : Velocity → ℝ) (e : Direction) (k : Fin 3) :
    Fisher.angular Ψ e k = fderiv ℝ Ψ e (cross (basisVec k) e) := by
  rw [← inner_basis (Fisher.angular Ψ e) k,Fisher.angular,← Curvature.triple,real_inner_comm,
    gradient,InnerProductSpace.toDual_symm_apply]

theorem profile_rotation (hf : ContDiff ℝ 2 F) (ha : 0 < a) (hn : ∀ V, 0 ≤ F V)
    (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) (k : Fin 3) (e : Direction) :
    slope (shifted_positive hf ha hn i j V u r) (vary i j hf V u r (spin k)) e =
    Fisher.angular (profile i j F a V u r) e k := by
  rw [angular_action,profile_action hf ha hn]
  change vary i j hf V u r (spin k) e / shiftedSection i j hf a V u r e = _
  simp only [vary_apply,shifted_apply_coord,move,spin,zero_smul,zero_add]

end ParticleFI
end FengWangKac.Boltzmann
