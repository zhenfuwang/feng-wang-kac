import FengWangKac.BoltzmannLargeGain

/-! # Uniform entropy production under an integrable square-gain criterion -/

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

theorem sqrt_entropy_le (hF : EntropyPair F (tensorDensity f)) :
    √(6*normalizedEntropy F (tensorDensity f)/n) ≤ 3*entropyScale F f := by
  have hp := hF.entropy_nonneg
  have hn : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have he := entropyScale_nonneg hF
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_eq_mul_inv,entropyScale]
  nlinarith only [sq_nonneg (normalizedEntropy F (tensorDensity f)),sq_nonneg (n:ℝ)⁻¹,
    mul_nonneg hp hn]

theorem LargeChanges.production_le (hz : LargeChanges W 1) (h : SoftPart b γ W R)
    (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D)
    (hn : 2 ≤ n) (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hi : FiniteProduction W F f k) (hu : Integrable (squareGain (largeRate b γ) f)) :
    production W F f k ≤
      (9*largeFrequency b γ 1 + 3*gainNorm (largeRate b γ) f)*entropyScale F f := by
  have hp := largeFrequency_nonneg b γ one_pos
  have ht : 0 ≤ gainNorm (largeRate b γ) f := sqrt_nonneg _
  have hh : normalizedEntropy F (tensorDensity f) ≤ entropyScale F f :=
    le_add_of_nonneg_right (by positivity)
  refine (hz.root h hf hγ hb hn hs hF hi hu).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6*largeFrequency b γ 1))
    (mul_le_mul_of_nonneg_left (sqrt_entropy_le hF) (add_nonneg hp ht))).trans_eq ?_
  ring

theorem root_production (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hK : 0 ≤ K) :
    ∃ B > 0, ∀ {R A : ℝ} {W : Rate} {f : Velocity → ℝ}, LogSlice f c C a A L →
      Integrable (squareGain (largeRate b γ) f) → SoftPart b γ W R →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {x : State n}, SectorLaw (lowEnergy K n) x → ∀ k : Fin n,
        production W x f k ≤ (B+3*gainNorm (largeRate b γ) f)*entropyScale x f := by
  obtain ⟨P,hp,hs⟩ := small_changes hc hC ha hl hγ hb hK
  have hm := largeFrequency_nonneg b γ one_pos
  refine ⟨P+9*largeFrequency b γ 1,by positivity,?_⟩
  intro R A W f hf hi h n hn x hx k
  let U := smallDeflection 1
  have h₁ := U.part h
  have h₂ := U.compl.part h
  have hS := lowEnergy_sector K n
  have hF := hx.entropy hS hf.density hf.bounds
  have hu := hs hf h₁ (smallDeflection_support W) hn hx k
  have hv := (largePart_support W 1).production_le h₂ hf hγ hb hn hx.symmetric hF
    (h₂.finite_of_bounds hf.density hf.bounds hS hx k) hi
  rw [production_split (U.partition W) h₁ h₂ hf.density hf.bounds hS hx k,add_assoc,add_mul]
  exact add_le_add hu hv

end FengWangKac.Boltzmann
