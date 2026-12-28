import FengWangKac.BoltzmannAppendixInput

/-! # Moving the velocity weight to the regular factor in the mixed term -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def reflect (g : Velocity → ℝ) (v : Velocity) := g (-v)

theorem Input.reflect (h : Input g B) : Input (reflect g) B := by
  refine ⟨h.continuous.comp continuous_neg,fun _ => h.nonneg _,fun _ => h.bounded _,?_⟩
  have hi := (integrable_comp_sub_left g (0:Velocity)).mpr h.integrable
  simpa only [reflect,zero_sub] using hi

theorem spin_transpose (g : Velocity → ℝ) (x : Spin) :
    (∫ v, spinProduct (tail 8) g (v,x)) =
      ∫ v, spinProduct (reflect g) (tail 8) (v,x) := by
  rw [← integral_sub_left_eq_self (fun v => spinProduct (tail 8) g (v,x)) volume (spoke x 0)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [spinProduct,reflect,partner,show spoke x 0-v-spoke x 0 = -v by abel,
    tail,bracket,norm_sub_rev (spoke x 0) v]
  ring

theorem potential_product (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) :
    Integrable (fun v => f v * potential γ g v) ∧
    (∫ v, f v * potential γ g v) =
      ∫ x, (∫ v, spinProduct f g (v,x)) ∂spinLaw γ := by
  have hi := hf.spin_int hg hγ
  have hj := hi.integral_prod_left
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp only [spinProduct,integral_const_mul] at hj he
  exact ⟨hj,he⟩

def weightPrice (γ : ℝ) := momentCost γ 1 (∫ v, tail 8 v)

theorem weightPrice_nonneg (γ : ℝ) : 0 ≤ weightPrice γ :=
  momentCost_nonneg _ zero_le_one (integral_nonneg tail_input.nonneg)

theorem Input.weighted (hg : Input g B) (hγ : VerySoft γ) :
    Expected volume (fun v => tail 8 v * potential γ g v) (weightPrice γ * ∫ v, g v) := by
  obtain ⟨hi,he⟩ := potential_product tail_input hg hγ
  obtain ⟨hj,he'⟩ := potential_product hg.reflect tail_input hγ
  refine ⟨hi,?_⟩
  simp_rw [spin_transpose] at he
  rw [he,← he']
  have h := hg.reflect.integrable.mul_const (weightPrice γ)
  refine (integral_mono hj h (fun v => mul_le_mul_of_nonneg_left
    (tail_input.moment hγ v).le (hg.reflect.nonneg v))).trans_eq ?_
  rw [integral_mul_const,mul_comm]
  exact congrArg (fun x => weightPrice γ * x) (integral_neg_eq_self g volume)

end Appendix

end FengWangKac.Boltzmann
