import FengWangKac.BoltzmannTiltHighFlux
import FengWangKac.BoltzmannTiltIntegration

/-! # Small changes relative to the original density at the initial time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

def CenteredPrice (b : Angular) (γ c C a L K P : ℝ) : Prop :=
  ∀ {D A : ℝ} {W : Rate} {f : Velocity → ℝ}, LogSlice f c C a A L →
    SoftPart b γ W D → SmallChanges W → ∀ {n : ℕ}, 2 ≤ n → ∀ {x : State n},
    SectorLaw (lowEnergy K n) x → ∀ k : Fin n,
      production W x f k ≤ P * entropyScale x f

theorem centered_price (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b₀ β ν₀ θ L₁ L₂) (hK : 0 ≤ K) :
    ∃ P > 0, CenteredPrice b₀ γ c C a L K P :=
  small_changes hc hC ha hl hγ hb hK

def smallPrice (n : ℕ) (b : Angular) (P L C a K R d : ℝ) :=
  highPrice b L (√(K*n)) d a + lowPrice n b P L C (2+R^2) d

theorem small_flux (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hp : 0 ≤ C₀) (hj : CenteredPrice b₀ γ c C a L M₀ C₀)
    (hw : SoftPart b₀ γ W K) (hs : SmallChanges W)
    (hn : 2 ≤ n) (hx : SectorLaw (lowEnergy M₀ n) x₀)
    (hh : normalizedEntropy x₀ (tensorDensity f) ≤ d) (ht : tailBudget R C a ≤ d) :
    (n:ℝ)⁻¹ * flux W x₀ f ≤ smallPrice n b₀ C₀ L C a M₀ R d := by
  let U := energyCut (2+R^2)
  have hS := lowEnergy_sector M₀ n
  have hw₁ := U.part hw
  have hw₂ := U.compl.part hw
  have hl := hs.mono (U.compl.le W)
  rw [flux_split (U.partition W) (sector_terms hS hx hw₁.bounded hf (label₀ hn))
    (sector_terms hS hx hw₂.bounded hf (label₀ hn)),mul_add]
  refine add_le_add (high_flux hf hγ hw₁ (above_energy _ _) hn hS hx hh ht) ?_
  exact low_flux hγ hw₂ hl (energy_complement _ _) (by positivity) hf hn hS hx hh (label₀ hn)
    hp (hj hf hw₂ hl hn hx _)

end Tilt

end Matching

end FengWangKac.Boltzmann
