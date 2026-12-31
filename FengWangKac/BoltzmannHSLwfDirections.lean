import FengWangKac.BoltzmannHSLweRelation

/-! # Block gradient and the four types of shell derivatives -/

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

open InnerProductSpace

def basisVec (k : Fin 3) : Velocity := EuclideanSpace.single k 1

theorem inner_basis (v : Velocity) (k : Fin 3) : ⟪v,basisVec k⟫_ℝ = v k := by
  simp [basisVec,EuclideanSpace.inner_single_right]

def other (ℓ : Fin n) (k : Fin 3) : Displacement n := (injectionAt ℓ (basisVec k),0,0,0)

def central (k : Fin 3) : Displacement n := (0,basisVec k,0,0)

def outward : Displacement n := (0,0,1,0)

def spin (k : Fin 3) : Displacement n := (0,0,0,basisVec k)

theorem injection_eq (i j : Fin n) (v : Velocity) :
    injectionAt i v j = if j = i then v else 0 := by
  by_cases h : j = i
  · subst j
    simp [injectionAt]
  simp [injectionAt,h]

theorem point_zero (hij : i ≠ j) (v w : Velocity) :
    point i j 0 v w = injectionAt i (v + (2:ℝ)⁻¹ • w) + injectionAt j (v - (2:ℝ)⁻¹ • w) := by
  funext m
  by_cases hi : m = i
  · subst m
    simp [point,assemble,injection_eq,hij]
  by_cases hj : m = j <;> simp [point,assemble,injection_eq,replacePair,hi,hj,hij.symm]

theorem move_other {ℓ : Fin n} (hi : ℓ ≠ i) (hj : ℓ ≠ j)
    (r : ℝ) (k : Fin 3) (v : Velocity) :
    move i j r (other ℓ k) v = injectionAt ℓ (basisVec k) := by
  funext m
  by_cases hm : m = i
  · subst m
    simp [move,other,point,assemble,injection_eq,hi.symm]
  by_cases hn : m = j
  · subst m
    simp [move,other,point,assemble,replacePair,injection_eq,hm,hj.symm]
  simp [move,other,point,replacePair,hm,hn]

theorem injection_deriv (hf : DifferentiableAt ℝ F V) (i : Fin n) (w : Velocity) :
    fderiv ℝ F V (injectionAt i w) = ⟪particleGradient F i V,w⟫_ℝ := by
  rw [particleGradient_eq hf,toDual_symm_apply]
  rfl

def joint (F : Configuration n → ℝ) (i j : Fin n) (V : Configuration n) :=
  particleGradient F i V + particleGradient F j V

def split (F : Configuration n → ℝ) (i j : Fin n) (V : Configuration n) :=
  (2:ℝ)⁻¹ • (particleGradient F i V - particleGradient F j V)

theorem point_deriv (hf : DifferentiableAt ℝ F V) (hij : i ≠ j) (v w : Velocity) :
    fderiv ℝ F V (point i j 0 v w) = ⟪joint F i j V,v⟫_ℝ + ⟪split F i j V,w⟫_ℝ := by
  rw [point_zero hij,map_add,injection_deriv hf,injection_deriv hf,
    inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    joint,split,inner_add_left,real_inner_smul_left,inner_sub_left]
  ring

theorem vary_other (hf : ContDiff ℝ 2 F) {ℓ : Fin n} (hi : ℓ ≠ i) (hj : ℓ ≠ j)
    (V : Configuration n) (u : Velocity) (r : ℝ) (k : Fin 3) (e : Direction) :
    vary i j hf V u r (other ℓ k) e = particleGradient F ℓ (location i j V u r e) k := by
  rw [vary_apply,move_other hi hj,injection_deriv (hf.differentiable (by norm_num) _),inner_basis]

theorem vary_central (hf : ContDiff ℝ 2 F) (hij : i ≠ j) (V : Configuration n)
    (u : Velocity) (r : ℝ) (k : Fin 3) (e : Direction) :
    vary i j hf V u r (central k) e = joint F i j (location i j V u r e) k := by
  simp only [vary_apply,move,central,zero_smul,map_zero,LinearMap.zero_apply,smul_zero,
    point_deriv (hf.differentiable (by norm_num) _) hij,inner_basis,inner_zero_right,add_zero]

theorem vary_outward (hf : ContDiff ℝ 2 F) (hij : i ≠ j) (V : Configuration n)
    (u : Velocity) (r : ℝ) (e : Direction) :
    vary i j hf V u r outward e = ⟪(e:Velocity),split F i j (location i j V u r e)⟫_ℝ := by
  simp only [vary_apply,move,outward,one_smul,map_zero,LinearMap.zero_apply,smul_zero,
    point_deriv (hf.differentiable (by norm_num) _) hij,inner_zero_right,add_zero,zero_add]
  exact real_inner_comm _ _

theorem vary_spin (hf : ContDiff ℝ 2 F) (hij : i ≠ j) (V : Configuration n)
    (u : Velocity) (r : ℝ) (k : Fin 3) (e : Direction) :
    vary i j hf V u r (spin k) e = r * cross e (split F i j (location i j V u r e)) k := by
  simp only [vary_apply,move,spin,zero_smul,zero_add,
    point_deriv (hf.differentiable (by norm_num) _) hij,inner_zero_right,real_inner_smul_right]
  rw [real_inner_comm (cross _ _),Curvature.triple,inner_basis]

end ParticleFI
end FengWangKac.Boltzmann
