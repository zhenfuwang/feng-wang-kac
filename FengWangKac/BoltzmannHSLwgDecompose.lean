import FengWangKac.BoltzmannHSLwgSum

/-! # Parseval identity for the shifted particle Fisher density -/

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

def blockSum (F : Configuration n → ℝ) (V : Configuration n) :=
  ∑ i, ‖particleGradient F i V‖^2

def density (a : ℝ) (F : Configuration n → ℝ) (V : Configuration n) :=
  blockSum F V / (a + F V)

def information (a : ℝ) (F : Configuration n → ℝ) := ∫ V, density a F V

theorem axis_norm (v : Velocity) (hr : 0 < r) (e : Direction) :
    ⟪(e:Velocity),v⟫_ℝ^2 + (r^2)⁻¹ * ∑ k, (r * cross e v k)^2 = ‖v‖^2 := by
  simp only [mul_pow,← Finset.mul_sum,← norm_coordinates,inv_mul_cancel_left₀
    (pow_ne_zero 2 hr.ne'),cross_norm_sq,unit_norm]
  ring

theorem split_norm (F : Configuration n → ℝ) (i j : Fin n) (V : Configuration n) :
    (1/2:ℝ) * ‖joint F i j V‖^2 + 2 * ‖split F i j V‖^2 =
      ‖particleGradient F i V‖^2 + ‖particleGradient F j V‖^2 := by
  rw [split,joint,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem combine_point (hf : ContDiff ℝ 2 F) (hij : i ≠ j) (V : Configuration n)
    (u : Velocity) (hr : 0 < r) (e : Direction) :
    combine i j r (fun Y => (vary i j hf V u r Y e)^2) =
      blockSum F (location i j V u r e) := by
  let W := location i j V u r e
  have hs : (∑ ℓ ∈ (Finset.univ.erase i).erase j, ∑ k, (vary i j hf V u r (other ℓ k) e)^2) =
      ∑ ℓ ∈ (Finset.univ.erase i).erase j, ‖particleGradient F ℓ W‖^2 := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hj := (Finset.mem_erase.mp hℓ).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
    simp only [vary_other hf hi hj,norm_coordinates,W]
  have hn := decompose_sum (fun v => ‖v‖^2) hij (fun i => particleGradient F i W)
  change _ = ∑ i, ‖particleGradient F i W‖^2
  rw [hn,combine,hs]
  simp only [vary_central hf hij,vary_outward hf hij,vary_spin hf hij]
  rw [axis_norm _ hr,← norm_coordinates (joint F i j _),add_assoc,split_norm,add_comm]

theorem budget_eq (hf : ContDiff ℝ 2 F) (hij : i ≠ j) (hn : ∀ V, 0 ≤ F V)
    (ha : 0 < a) (V : Configuration n) (u : Velocity) (hr : 0 < r) :
    budget i j hf a V u r = ∫ e : Direction, density a F (location i j V u r e) ∂surface := by
  let p (Y : Displacement n) (e : Direction) := (vary i j hf V u r Y e)^2 /
    shiftedSection i j hf a V u r e
  have hi (Y) : Integrable (p Y) surface :=
    scalar_integrable (shifted_positive hf ha hn i j V u r) _
  refine (combine_integral i j r hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  dsimp only [p]
  rw [combine_div,combine_point hf hij V u hr,shifted_apply_coord]
  rfl

theorem Related.on_sphere (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (hgap : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ) (hij : i ≠ j) (he : SymmetricPair i j G)
    (hf : ∀ V, 0 ≤ F V) (hg : ∀ V, 0 ≤ G V) (ha : 0 < a)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) :
    (∫ e : Direction, density a G (location i j V u r e) ∂surface) ≤
      ∫ e : Direction, density a F (location i j V u r e) ∂surface := by
  rw [← budget_eq H.right hij hg ha _ _ hr,← budget_eq H.left hij hf ha _ _ hr]
  exact H.budget_le hb hh hgap hγ hij he hf hg ha V u hr

end ParticleFI
end FengWangKac.Boltzmann
