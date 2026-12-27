import FengWangKac.BoltzmannGainOrder
import FengWangKac.BoltzmannBoundedProduction

/-! # The square-root criterion for the large-change production -/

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

def largeRate (b : Angular) (γ : ℝ) := largePart (full b γ) 1

theorem largeRate_bounded (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) :
    (largeRate b γ).pair.Bounded (largeFrequency b γ 1) :=
  (largePart_support _ _).bounded one_pos hb hγ.2 (largePart_le _ _)

theorem largePart_mono (hd : ∀ z, W' z ≤ W z) (τ : ℝ) (z : Event) :
    largePart W' τ z ≤ largePart W τ z := by
  let U := (smallDeflection τ).compl
  change U.keep W' z ≤ U.keep W z
  by_cases hz : z ∈ U.region
  · rw [U.inside W' hz,U.inside W hz]
    exact hd z
  rw [U.outside W' hz,U.outside W hz]

theorem LargeChanges.le_large (h : LargeChanges W 1) (hd : ∀ z, W z ≤ full b γ z)
    (z : Event) : W z ≤ largeRate b γ z := by
  by_cases hz : W z = 0
  · exact hz.trans_le ((largeRate b γ).nonneg _)
  rw [largeRate,largePart,(smallDeflection 1).compl.inside _ (show z ∈
    (smallDeflection 1).compl.region from (h z hz).not_ge)]
  exact hd z

theorem LogSlice.square_gain (hf : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (ha : A < 2*a) :
    Integrable (squareGain W f) ∧ gainNorm W f ≤ K * gaussianGainFactor c C a A (1/2) := by
  have he := hf.bounds.gain_estimate hf.density hw (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by linarith only [ha])
  have hi := he.integrable
  have hx := he.bound
  rw [pairReference_integrable] at hi
  rw [gainMoment,pairReference_integral] at hx
  simp only [squareGain_eq W hf.density] at hi hx
  rw [gainNorm,Real.sqrt_eq_rpow]
  exact ⟨hi,by simpa only [show (1-1/2:ℝ) = 1/2 by norm_num] using hx⟩

theorem LargeChanges.root (hz : LargeChanges W 1) (h : SoftPart b γ W R)
    (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D)
    (hn : 2 ≤ n) (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hi : FiniteProduction W F f k) (hu : Integrable (squareGain (largeRate b γ) f)) :
    let H := normalizedEntropy F (tensorDensity f)
    let M := largeFrequency b γ 1
    production W F f k ≤ 6*M*H + (M + gainNorm (largeRate b γ) f)*√(6*H/n) := by
  have hw := largeRate_bounded hb hγ
  have hd := hz.le_large h.dominated
  obtain ⟨ht,hg⟩ := hf.gainNorm_mono hw hd hu
  refine (hi.log_production.root hs hF hf.density hn (Rate.bounded_of_le hw hd) ht).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl hg) (sqrt_nonneg _))

end FengWangKac.Boltzmann
