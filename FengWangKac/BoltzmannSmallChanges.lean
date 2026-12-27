import FengWangKac.BoltzmannEnergySum
import FengWangKac.BoltzmannDiagonalProduction

/-! # Small velocity changes for general logarithmically controlled densities -/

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

theorem outerTail_diagonal_compl (hs : SmallChanges W) (γ : ℝ) :
    OuterTail ((diagonalCut γ).compl.keep W) γ 1 :=
  ⟨hs.mono ((diagonalCut γ).compl.le W),fun _ h => (diagonalCut γ).compl.support h,
    fun z _ => pairSize_one z.1⟩

/-- The small-change estimate of Section 9. Choose the constant before the rate,
the particle number, the reference slice or the state on the invariant sector. -/
theorem small_changes (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hK : 0 ≤ K) :
    ∃ B > 0, ∀ {R A : ℝ} {W : Rate} {f : Velocity → ℝ}, LogSlice f c C a A L →
      SoftPart b γ W R → SmallChanges W → ∀ {n : ℕ}, 2 ≤ n → ∀ {x : State n},
      SectorLaw (lowEnergy K n) x → ∀ k : Fin n,
        production W x f k ≤ B * entropyScale x f := by
  obtain ⟨P,hp,hd⟩ := diagonal_production hc hC ha hl b
  let U := outerProductionCost b γ ν₀ a C L K
  refine ⟨P+|U|,by positivity,?_⟩
  intro R A W f hf h hs n hn x hx k
  have hz := lowEnergy_sector K n
  let T := diagonalCut γ
  have hi := hd hf hγ (T.part h) (diagonalCut_support γ W) hn hz hx k
  have ho := (outerTail_diagonal_compl hs γ).production_le (T.compl.part h)
    hf hγ hb hn hK hx k
  rw [production_split (T.partition W) (T.part h) (T.compl.part h) hf.density hf.bounds hz hx k,
    add_mul]
  exact add_le_add hi (ho.trans (mul_le_mul_of_nonneg_right (le_abs_self U)
    (entropyScale_nonneg (hx.entropy hz hf.density hf.bounds))))

end FengWangKac.Boltzmann
