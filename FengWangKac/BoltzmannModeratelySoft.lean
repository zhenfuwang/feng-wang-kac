import FengWangKac.BoltzmannSoftAdditive
import FengWangKac.BoltzmannSoftRemoval

/-! # An inverse particle bound for moderately soft potentials -/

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

def softLinearConstant (a m L B D : ℝ) :=
  softCoefficient a m L B D * linearConstant (thermalScale a*L) (1/(2*a))

theorem RegularSlice.linear_pos (h : RegularSlice f a m L) (hB : 0 < B) (hD : 0 ≤ D) :
    0 < softLinearConstant a m L B D :=
  mul_pos (h.coefficient_pos hB hD) (linearConstant_pos h.bounds.upper_pos h.bounds.decay)

theorem ActiveBound.production (hd : ActiveBound W γ D) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hD : 0 ≤ D) (h : RegularSlice f a m L)
    (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W) (hi : W.pair.Bounded K)
    (hn : 2 ≤ n) (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    Boltzmann.production W x f k ≤ softLinearConstant a m L b.betaTwo D *
      (normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹) :=
  hx.additive_production hs hn hi h.density h.continuous.measurable h.bounds
    (h.bounds.linear_moment h.density) (h.coefficient_pos b.second_pos hD)
    (h.centered_bound hb hl hγ hD hd hw ha hi) k

theorem moderate_active (W : Rate) (hl : -2 ≤ γ) : ActiveBound W γ 1 := by
  intro p hr _
  rcases (speed_nonneg p).eq_or_lt with he | hp
  · simp [radialFactor,← he]
  rw [radialFactor_eq γ hp]
  exact rpow_le_one hp.le hr (by linarith only [hl])

theorem moderate_production (b : Angular) (hl : -2 ≤ γ) (hγ : γ ≤ 0) (a m L : ℝ) :
    SoftProduction b γ a m L (softLinearConstant a m L b.betaTwo 1) := by
  intro n hn ε he f hf S R hs x hx k
  exact (moderate_active _ hl).production he.folded (by linarith only [hl]) hγ zero_le_one
    hf (cutoff_le _ _ _) (cutoff_axial _ _ _)
    (cutoff_frequency he.folded hγ he.range.1 he.range.2) hn hs hx k

/-- The entire interval from the endpoint γ = -2 through Maxwell molecules,
including non-integrable angular kernels. -/
theorem moderately_soft (hb : b.Folded) (hl : -2 ≤ γ) (hγ : γ ≤ 0)
    (hu : SoftSolution b γ u T a m L) (hn : 2 ≤ n) (ht : t ∈ Icc 0 T) :
    let y := hu.initial.datum.solution hn hb hγ t
    let C := softLinearConstant a m L b.betaTwo 1 + 1
    EntropyPair y (tensorDensity (u t)) ∧ normalizedEntropy y (tensorDensity (u t)) ≤
      (n:ℝ)⁻¹ * (exp (C*t)-1) :=
  SoftProduction.entropy (moderate_production b hl hγ a m L) hn hb (by linarith only [hl]) hγ
    (hu.initial.linear_pos b.second_pos zero_le_one).le hu ht

end FengWangKac.Boltzmann
