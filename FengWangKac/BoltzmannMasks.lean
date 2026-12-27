import FengWangKac.BoltzmannMaskPair
import FengWangKac.BoltzmannGeneratorBound

/-! # Normalized sums over pairs with collision-invariant masks -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def Masks (W : Rate) (β : Fin n → Fin n → Configuration n → ℝ) : Prop :=
  ∀ i j, ∀ hi : i ≠ j, (W.particle hi).Mask (β i j)

theorem masks_one (W : Rate) (n : ℕ) : Masks W (fun _ _ _ => (1:ℝ) : Fin n → Fin n → _) :=
  fun _ _ _ => Jump.Mask.one _

def maskedMean (β : Fin n → Fin n → Configuration n → ℝ) (U : Pair → ℝ)
    (V : Configuration n) :=
  normalization n * pairs (fun i j => β i j V * U (extract i j V))

def maskedDissipation (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    (β : Fin n → Fin n → Configuration n → ℝ) :=
  normalization n * pairs (fun i j => if hi : i ≠ j then weightedCost W F f hi (β i j) else 0)

theorem maskedMean_one (U : Pair → ℝ) (V : Configuration n) :
    maskedMean (fun _ _ _ => 1) U V = (n:ℝ)⁻¹ * pairAverage U V := by
  simp only [maskedMean,normalization,one_mul,pairAverage,mul_assoc]

theorem Masks.mean {U : Pair → ℝ} (hm : Masks W β)
    (hi : ∀ i j, i ≠ j → Integrable (fun V => F V * U (extract i j V))) :
    Integrable (fun V => F V * maskedMean β U V) ∧
    expectation F (maskedMean β U) =
      normalization n * pairs (fun i j => ∫ V, β i j V * (F V * U (extract i j V))) := by
  let H (i j : Fin n) (V : Configuration n) := β i j V * (F V * U (extract i j V))
  have hh (i j : Fin n) (h : i < j) : Integrable (H i j) :=
    (hm i j h.ne).weighted (hi i j h.ne)
  have he (V : Configuration n) : F V * maskedMean β U V =
      normalization n * pairs (fun i j => H i j V) := by
    rw [maskedMean,mul_left_comm, pairs_mul _ (F V)]
    simp only [H,mul_left_comm (F V)]
  unfold expectation
  simp_rw [he]
  refine ⟨(integrable_pairs hh).const_mul _,?_⟩
  rw [integral_const_mul,integral_pairs hh]

theorem Masks.dissipation_le (hm : Masks W β) (hn : 2 ≤ n) (hf : PositiveDensity f)
    (hi : FiniteProduction W F f k) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) :
    maskedDissipation W F f β ≤ dissipation W F f := by
  refine mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => ?_) (normalization_pos hn).le
  rw [dif_pos hij.ne,costPair_eq W _ _ hij.ne]
  have h := hi.pair i j hij.ne
  have hz := hm i j hij.ne
  refine integral_mono_ae (hz.integrable h.cost) h.cost ?_
  filter_upwards [h.pointwise hp (tensorDensity_pos hf.pos)] with z he
  exact mul_le_of_le_one_left he.1 (hz.range _).2

end FengWangKac.Boltzmann
