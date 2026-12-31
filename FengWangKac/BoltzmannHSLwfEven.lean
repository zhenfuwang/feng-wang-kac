import FengWangKac.BoltzmannHSLwfDirections

/-! # Symmetry and the logarithmic extension off the sphere -/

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

/-- Evenness in the relative velocity of the chosen labels. -/
def SymmetricPair (i j : Fin n) (F : Configuration n → ℝ) :=
  ∀ V : Configuration n, F (V ∘ Equiv.swap i j) = F V

theorem along_swap (hij : i ≠ j) (hf : Continuous F) (he : SymmetricPair i j F)
    (V : Configuration n) :
    along i j hf (V ∘ Equiv.swap i j) =
      rotate (LinearIsometryEquiv.neg ℝ) (along i j hf V) := by
  ext e
  change along i j hf (V ∘ Equiv.swap i j) e = along i j hf V (-e)
  rw [along_apply hij,along_apply hij,collide_permute,Equiv.swap_apply_left,
    Equiv.swap_apply_right,he,← collide_swap j i]

theorem symmetric_response (hP : Resolvent P) (hh : 0 < h) (γ : ℝ)
    (hij : i ≠ j) (hf : Continuous F) (he : SymmetricPair i j F) :
    SymmetricPair i j (response P h γ i j hf) := by
  intro V
  have hx : extract i j (V ∘ Equiv.swap i j) = (extract i j V).swap := by simp [extract]
  rw [response,response,hx,speed_swap]
  split
  · exact rfl
  next hv =>
    have ht := mul_pos hh (Real.rpow_pos_of_pos
      ((speed_nonneg _).lt_of_ne (Ne.symm hv)) γ)
    rw [incoming_swap hv,along_swap hij hf he,hP.covariant ht,rotate_apply]
    change _ = _
    simp only [show ∀ e : Direction, turn (LinearIsometryEquiv.neg ℝ) e = -e from fun _ => rfl,
      neg_neg]

theorem point_swap (hij : i ≠ j) (V : Configuration n) (u z : Velocity) :
    point i j V u (-z) = point i j V u z ∘ Equiv.swap i j := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_left,point,point,replace_first,replace_second hij]
    simp [assemble,sub_eq_add_neg]
  by_cases hj : k = j
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_right,point,point,replace_second hij,replace_first]
    simp [assemble]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp [point,replacePair,hi,hj]

def profile (i j : Fin n) (F : Configuration n → ℝ) (a : ℝ) (V : Configuration n)
    (u : Velocity) (r : ℝ) (z : Velocity) : ℝ := log (a + F (location i j V u r z))

theorem profile_even (hij : i ≠ j) (he : SymmetricPair i j F) (a : ℝ)
    (V : Configuration n) (u : Velocity) (r : ℝ) (z : Velocity) :
    profile i j F a V u r (-z) = profile i j F a V u r z := by
  rw [profile,profile,location,location,smul_neg,point_swap hij,he]

theorem profile_smooth (hf : ContDiff ℝ 2 F) (ha : 0 < a) (hn : ∀ V, 0 ≤ F V)
    (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) :
    ContDiff ℝ 2 (profile i j F a V u r) :=
  (contDiff_const.add (hf.comp (location_smooth i j V u r))).log
    fun _ => (add_pos_of_pos_of_nonneg ha (hn _)).ne'

theorem shifted_apply_coord (hf : ContDiff ℝ 2 F) (i j : Fin n) (a : ℝ)
    (V : Configuration n) (u : Velocity) (r : ℝ) (e : Direction) :
    shiftedSection i j hf a V u r e = a + F (location i j V u r e) := rfl

theorem shifted_positive (hf : ContDiff ℝ 2 F) (ha : 0 < a) (hn : ∀ V, 0 ≤ F V)
    (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) :
    Positive (shiftedSection i j hf a V u r) :=
  fun _ => add_pos_of_pos_of_nonneg ha (hn _)

theorem profile_exp (hf : ContDiff ℝ 2 F) (ha : 0 < a) (hn : ∀ V, 0 ≤ F V)
    (i j : Fin n) (V : Configuration n) (u : Velocity) (r : ℝ) (e : Direction) :
    exp (profile i j F a V u r e) = shiftedSection i j hf a V u r e :=
  exp_log (add_pos_of_pos_of_nonneg ha (hn _))

end ParticleFI
end FengWangKac.Boltzmann
