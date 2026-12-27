import FengWangKac.BoltzmannHighCount

/-! # Quadratic localization from an additive bound on the square -/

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

theorem envelope_pool (hj : ∀ p, J p ^ 2 ≤ P p.1 + P p.2)
    (hv : ∑ i, P (V i) ≤ A*n) (hw : ∑ i, P (Ξ i) ≤ A*n) :
    pool J (V,Ξ) ≤ 8*A*(n:ℝ)^2 := by
  have he (i j : Fin n) : (if i ≠ j then poolEntry J (V,Ξ) i j else 0) ≤
      2*(P (V i)+P (Ξ i)) + 2*(P (V j)+P (Ξ j)) := by
    refine le_trans (b := poolEntry J (V,Ξ) i j) ?_ ?_
    · split
      · exact le_rfl
      unfold poolEntry
      positivity
    simp only [poolEntry]
    linarith only [hj (V i,V j),hj (V i,Ξ j),hj (Ξ i,V j),hj (Ξ i,Ξ j)]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => he i j).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem envelope_pair [IsProbabilityMeasure μ] (he : Expected μ P A)
    (hm : Measurable J) (hj : ∀ p, J p ^ 2 ≤ P p.1 + P p.2) :
    Expected (μ.prod μ) (fun z => J z ^ 2) (2*A) := by
  have hp : Expected (μ.prod μ) (fun z => P z.1 + P z.2) (2*A) := by
    refine ⟨(he.integrable.comp_fst μ).add (he.integrable.comp_snd μ),?_⟩
    rw [integral_add (he.integrable.comp_fst μ) (he.integrable.comp_snd μ),
      integral_fun_fst,integral_fun_snd,two_mul]
    simpa using add_le_add he.le he.le
  exact hp.mono (hm.pow_const 2) (fun _ => sq_nonneg _) hj

theorem envelope_rows [IsProbabilityMeasure μ] (he : Expected μ P A)
    (hm : Measurable J) (hj : ∀ p, J p ^ 2 ≤ P p.1 + P p.2) (hv : ∑ i, P (V i) ≤ A*n) :
    ∑ i, rowSquare μ J (V i) ≤ 2*A*n := by
  have hx (x : Velocity) : rowSquare μ J x ≤ P x + A :=
    (((Expected.const μ (P x)).add he).mono
      ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
      (fun _ => sq_nonneg _) (fun y => hj (x,y))).le
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx (V i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hv]

end FengWangKac.Boltzmann
