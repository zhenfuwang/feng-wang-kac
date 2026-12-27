import FengWangKac.BoltzmannHighMask
import FengWangKac.BoltzmannPovznerSum

/-! # High-energy pairs and the conserved energy per particle -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem eitherMark_mean (hn : 2 ≤ n) (m : ℝ) (V : Configuration n) :
    perParticle (eitherMark m) V = highFraction m V := by
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n:ℝ)-1 ≠ 0 := by linarith
  rw [perParticle_sum,normalization,mul_assoc]
  change (n:ℝ)⁻¹ * (((n:ℝ)-1)⁻¹ * pairs (fun i j => highMark m (V i) + highMark m (V j))) = _
  rw [pair_projection (fun i => highMark m (V i)),inv_mul_cancel_left₀ hx]
  rfl

theorem bothMark_mean (hn : 2 ≤ n) (m : ℝ) (V : Configuration n) :
    perParticle (bothMark m) V ≤ highFraction m V ^ 2 := by
  have hl : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx : 0 < (n:ℝ)-1 := by linarith
  let J := fun i j => highMark m (V i) * highMark m (V j)
  have he := pairs_both_le_sum (A := J)
    (fun _ _ => mul_nonneg (highMark_nonneg _ _) (highMark_nonneg _ _))
  have hs (i j) : J i j + J j i = 2*J i j := by simp only [J,two_mul,mul_comm]
  simp_rw [hs] at he
  rw [← pairs_mul] at he
  have hh : ∑ i, ∑ j, J i j = ((n:ℝ) * highFraction m V)^2 := by
    rw [count_eq (by omega),sq,Finset.sum_mul]
    simp only [J,Finset.mul_sum]
  rw [hh] at he
  rw [perParticle_sum,normalization]
  change (n:ℝ)⁻¹ * ((n:ℝ)-1)⁻¹ * pairs J ≤ _
  field_simp
  linarith only [he,mul_nonneg (sub_nonneg.mpr hl) (by positivity : 0 ≤ (n:ℝ)*highFraction m V^2)]

theorem fraction_energy (hn : 0 < n) (hv : V ∈ lowEnergy K n) (m : ℝ) :
    m * highFraction m V ≤ 4*K := by
  have he : ∑ i, linearEnergy (V i) ≤ K*n := by
    change FengWangKac.energy V ≤ _ at hv
    simpa only [linearEnergy,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,FengWangKac.energy_eq] using hv
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => highMark_energy m (V i))
  rw [← Finset.mul_sum,← Finset.mul_sum,← count_eq hn] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith only [hh,he]

theorem bothMark_energy (hn : 2 ≤ n) (hv : V ∈ lowEnergy K n) (hm : 0 ≤ m) :
    m * perParticle (bothMark m) V ≤ 4*K * highFraction m V := by
  refine (mul_le_mul_of_nonneg_left (bothMark_mean hn m V) hm).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fraction_energy (by omega) hv m) (highFraction_nonneg _ _)

end FengWangKac.Boltzmann
