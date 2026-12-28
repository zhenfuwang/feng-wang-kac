import FengWangKac.LandauCutEvolution
import FengWangKac.HigherBernsteinNorm
import FengWangKac.OrderedEnergy

/-! # The full Hessian dissipation for unnormalized spatial jets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def energy (n : ℕ) (S : DiffusionFrame) (f : Velocity → ℝ) (x : Velocity) :=
  ∑ I : Fin n → Fin 3, frameQuadratic S (gradient (orderedD I f) x)

theorem energy_nonneg (n : ℕ) (S : DiffusionFrame) (f : Velocity → ℝ) (x : Velocity) :
    0 ≤ energy n S f x := Finset.sum_nonneg fun _ _ => frameQuadratic_nonneg _ _

theorem square_succ (n : ℕ) (f : Velocity → ℝ) (x : Velocity) :
    orderedSquare (n+1) f x = ∑ I : Fin n → Fin 3, ‖gradient (orderedD I f) x‖^2 := by
  let e : Fin 3 × (Fin n → Fin 3) ≃ (Fin (n+1) → Fin 3) := Fin.consEquiv fun _ => Fin 3
  rw [orderedSquare,← Equiv.sum_comp e (fun I => orderedD I f x ^ 2),Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← basis_squares]
  refine Finset.sum_congr rfl fun i _ => ?_
  change orderedD (Fin.cons i I) f x ^ 2 = _
  rw [orderedD_cons,gradient_inner]

def Coercive (c : ℝ) (x : Velocity) (S : DiffusionFrame) :=
  ∀ p, c / bracket x^3 * ‖p‖^2 ≤ frameQuadratic S p

theorem Coercive.energy_le (he : Coercive c x S) (n : ℕ) (f : Velocity → ℝ) :
    c / bracket x^3 * orderedSquare (n+1) f x ≤ energy n S f x := by
  rw [square_succ,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => he _

theorem Coercive.control (he : Coercive c x S) (hc : 0 < c) (f : Velocity → ℝ)
    (hi : I.length = n+1) :
    |partialD I f x| ≤ bracket x^2 * (√c)⁻¹ * √(energy n S f x) := by
  have hm := he.energy_le n f
  have hn := energy_nonneg n S f x
  have hb := bracket_pos x
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)] at hm
  refine (word_le hi f x).trans ?_
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hn,← pow_mul,
    mul_right_comm,← div_eq_mul_inv,le_div_iff₀ hc,mul_comm _ c]
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one x) (by decide : 3 ≤ 2*2)) hn)

end Cut

end Landau

end FengWangKac
