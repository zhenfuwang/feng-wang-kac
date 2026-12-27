import FengWangKac.BoltzmannShellSquare
import FengWangKac.BoltzmannLocalizedQuadratic

/-! # Squared sums over two sparse clouds of velocities -/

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

variable {J : Pair → ℝ}

theorem pool_of_rows
    (hx : ∀ v, ∑ i, J (v,V i)^2 ≤ A*n) (hy : ∀ v, ∑ i, J (v,Ξ i)^2 ≤ A*n) :
    pool J (V,Ξ) ≤ 4*A*(n:ℝ)^2 := by
  have hi (i : Fin n) : (∑ j, if i ≠ j then poolEntry J (V,Ξ) i j else 0) ≤
      4*(A*n) := by
    refine le_trans (b := ∑ j, poolEntry J (V,Ξ) i j) (Finset.sum_le_sum fun j _ => ?_) ?_
    · split
      · exact le_refl _
      unfold poolEntry
      positivity
    simp only [poolEntry,Finset.sum_add_distrib]
    linarith only [hx (V i),hy (V i),hx (Ξ i),hy (Ξ i)]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def sparseFactor (a m L B : ℝ) :=
  2 * shellSquare m L B + projectionSquare a m L B

theorem sparseFactor_nonneg (a m L B : ℝ) : 0 ≤ sparseFactor a m L B :=
  add_nonneg (mul_nonneg two_pos.le (shellSquare_nonneg _ _ _)) (projectionSquare_nonneg _ _ _ _)

theorem SoftPart.sample_row_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n)
    (hV : V ∈ sparse (r^4) (r^10)) (v : Velocity) :
    ∑ i, centered W f (v,V i)^2 ≤ sparseFactor a m L b.betaTwo * r^2 * n := by
  have he : ballCount (r^4) Finset.univ V v ≤ n * (2*r^10) := by
    refine (ballCount_le _ _ _ _).trans ?_
    rw [← count_occupancy hn]
    exact mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
  have hρ : r^4 ≤ 1 := pow_le_one₀ hr.le hu
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    h.centered_square_of_input hs hf (by positivity) hρ (v,V i))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hj := pow_le_pow_of_le_one hr.le hu (by norm_num : (2:ℕ) ≤ 16)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left he
      (div_nonneg (shellSquare_nonneg _ _ _) (sq_nonneg _))) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((show (r^4)^4 = r^16 by ring).trans_le hj)
        (projectionSquare_nonneg _ _ _ _)) (Nat.cast_nonneg _))) ?_
  unfold sparseFactor
  exact le_of_eq (by field_simp)

theorem SoftPart.scaled_pool_of_input (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : ShellInput W b f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n)
    (hV : V ∈ sparse (r^4) (r^10)) (hΞ : Ξ ∈ sparse (r^4) (r^10)) :
    pool (fun p => r⁻¹ * centered W f p) (V,Ξ) ≤ 4*sparseFactor a m L b.betaTwo*(n:ℝ)^2 := by
  have he (X : Configuration n) (hX : X ∈ sparse (r^4) (r^10)) (v : Velocity) :
      ∑ i, (r⁻¹ * centered W f (v,X i))^2 ≤ sparseFactor a m L b.betaTwo*n := by
    simp only [mul_pow,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h.sample_row_of_input hs hf hr hu hn hX v)
      (sq_nonneg _)).trans_eq ?_
    field_simp
  exact pool_of_rows (he V hV) (he Ξ hΞ)

theorem SoftPart.sample_row (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n)
    (hV : V ∈ sparse (r^4) (r^10)) (v : Velocity) :
    ∑ i, centered W f (v,V i)^2 ≤ sparseFactor a m L b.betaTwo * r^2 * n :=
  SoftPart.sample_row_of_input h hs (hf.shellInput h) hr hu hn hV v

theorem SoftPart.scaled_pool (h : SoftPart b γ W K) (hs : OnShell W (r^4))
    (hf : RegularSlice f a m L) (hr : 0 < r) (hu : r ≤ 1) (hn : 0 < n)
    (hV : V ∈ sparse (r^4) (r^10)) (hΞ : Ξ ∈ sparse (r^4) (r^10)) :
    pool (fun p => r⁻¹ * centered W f p) (V,Ξ) ≤ 4*sparseFactor a m L b.betaTwo*(n:ℝ)^2 :=
  SoftPart.scaled_pool_of_input h hs (hf.shellInput h) hr hu hn hV hΞ

end FengWangKac.Boltzmann
