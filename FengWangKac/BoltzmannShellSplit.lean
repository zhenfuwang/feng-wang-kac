import FengWangKac.BoltzmannActiveLog

/-! # Finite entropy production on bounded energy sectors for general reference densities -/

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

theorem SoftPart.finite_of_bounds (h : SoftPart b γ W K) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    FiniteProduction W x f k := by
  obtain ⟨d,M,hd⟩ := hx.band
  have hl := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hg.floor_pos R) (show f v ∈ Icc _ _ from ⟨hg.local_floor hv,hg.upper_const v⟩)
  exact hs.finite_production h.bounded hf hl hd k

theorem production_split {W₁ W₂ : Rate} (h : Combination W W₁ W₂ 1 1)
    (h₁ : SoftPart b γ W₁ K) (h₂ : SoftPart b γ W₂ K)
    (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    production W x f k = production W₁ x f k + production W₂ x f k := by
  simpa only [one_mul] using h.production_eq hf
    (pairIntegrable_of_bounded h₁.bounded hf.integrable)
    (pairIntegrable_of_bounded h₂.bounded hf.integrable)
    (h₁.finite_of_bounds hf hg hs hx k) (h₂.finite_of_bounds hf hg hs hx k)

theorem ShellInput.finite (hf : ShellInput W b f a m L) (h : SoftPart b γ W K)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    FiniteProduction W x f k :=
  h.finite_of_bounds hf.density hf.bounds hs hx k

theorem ShellInput.partition (hf : ShellInput W b f a m L) (h : SoftPart b γ W K)
    (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) (ρ : ℝ) :
    production W x f k = production (W.near ρ) x f k + production (W.far ρ) x f k :=
  production_split (W.speed_partition ρ) (h.near ρ) (h.far ρ) hf.density hf.bounds hs hx k

end FengWangKac.Boltzmann
