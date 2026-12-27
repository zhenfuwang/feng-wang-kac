import FengWangKac.BoltzmannDiagonalParameters

/-! # Uniform entropy production near the diagonal for two unrelated Gaussian exponents -/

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

namespace DiagonalParameters

variable (P : DiagonalParameters c C a L)

def radius := clusterRoot (crowdFactor P.τ P.M)

theorem radius_scale : ClusterScale (crowdFactor P.τ P.M) P.radius :=
  clusterRoot_scale (crowdFactor_pos P.temperature P.positive).le

def coefficient (B : ℝ) := softScale P.m P.M * B * (P.radius^4)⁻¹

theorem coefficient_nonneg (hB : 0 ≤ B) : 0 ≤ P.coefficient B :=
  mul_nonneg (mul_nonneg (softScale_nonneg _ _) hB) (by positivity)

def cost (B : ℝ) :=
  innerCost P.τ P.m P.M B P.radius + excessCost (P.coefficient B)

theorem cost_pos (hB : 0 < B) : 0 < P.cost B :=
  add_pos (innerCost_pos P.temperature P.positive _ hB P.radius_scale.pos)
    (excessCost_pos (P.coefficient_nonneg hB.le))

theorem production_le (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (h : SoftPart b γ W K) (hz : InDiagonal W γ) (hn : 2 ≤ n)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production W x f k ≤ P.cost b.betaTwo * entropyScale x f := by
  have hi := hf.diagonal_input hγ h hz (P.density hf) P.gain P.log
  have hr := P.radius_scale
  have hp : 0 < P.radius^4 := pow_pos hr.pos _
  have hu := (h.near (P.radius^4)).inner_of_input (near_speed _ _)
    (hi.mono (W.near_le _)) hr hn hs hx k
  have hv := hx.bounded_excess hs hn (h.far (P.radius^4)).bounded hf.density
    hf.continuous.measurable hf.bounds (P.coefficient_nonneg b.second_pos.le)
    (hz.far_excess h hi hp) k
  rw [hi.partition h hs hx k (P.radius^4),cost,add_mul]
  exact add_le_add hu hv

end DiagonalParameters

theorem diagonal_production (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (b : Angular) :
    ∃ D > 0, ∀ {γ K A : ℝ} {W : Rate} {f : Velocity → ℝ}, LogSlice f c C a A L →
      VerySoft γ → SoftPart b γ W K → InDiagonal W γ →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {S : Set (Configuration n)} {R : ℝ} {x : State n},
        Sector S R → SectorLaw S x → ∀ k : Fin n,
        production W x f k ≤ D * entropyScale x f := by
  obtain ⟨P⟩ := diagonal_parameters hc hC ha hl
  refine ⟨P.cost b.betaTwo,P.cost_pos b.second_pos,?_⟩
  intro γ K A W f hf hγ h hz n hn S R x hs hx k
  exact P.production_le hf hγ h hz hn hs hx k

end FengWangKac.Boltzmann
