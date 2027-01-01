import FengWangKac.BoltzmannStaticProjected

/-! # A one-site entropy increment with a signed energy payment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}

def Budget (B : ℝ) := ∀ f I, Site f I 0 → Expected volume (siteWeight f 0) (B * siteCost f I 0)

theorem budget : ∃ B, 0 < B ∧ Budget B := by
  obtain ⟨B,hB,hh⟩ := site_budget
  exact ⟨B,hB,fun f I => hh f I 0⟩

def price (C R : ℝ) := (2+C)*R

def coefficient (m : ℕ) (B C M R δ : ℝ) :=
  (logCost m * B + C*M) / R^m + price C R * (2*δ)

theorem price_pos (hC : 0 ≤ C) (hR : 1 ≤ R) : 0 < price C R := by
  have hr := zero_lt_one.trans_le hR
  unfold price
  positivity

theorem coefficient_nn (m : ℕ) (hB : 0 < B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hR : 1 ≤ R) (hδ : 0 ≤ δ) :
    0 ≤ coefficient m B C M R δ := by
  have hr := zero_lt_one.trans_le hR
  have hp := logCost_pos m
  have hc := price_pos hC hR
  unfold coefficient
  positivity

def Predicts (g : Velocity → ℝ) (δ : ℝ) (i : Fin n)
    (P : (Configuration n → ℝ) → ℝ) :=
  ∀ F, ExchangeableDensity F → EntropyPair F (tensorDensity g) →
    ∀ f I, Site f I 0 → site (positive_count i) F =ᵐ[volume] f →
      velocityL1 f g ≤ 2*δ*siteCost f I 0 + P F

def charge (g : Velocity → ℝ) (C R : ℝ) (i : Fin n)
    (P : (Configuration n → ℝ) → ℝ) (F : Configuration n → ℝ) :=
  price C R * P F + C * (marginalMean F i (weight 0) - energyMean g)

theorem row_bound (hg : Reference g m C M) (hb : Budget B)
    (hR : 1 ≤ R) (hp : Predicts g δ i P₂) :
    RowBound g 0 (coefficient m B C M R δ) i (charge g C R i P₂) := by
  intro F J hs hF hJ hc hi
  obtain ⟨f,hf,he⟩ := site_rep hF hg.law (positive_count i)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := row_fields hs hF hg.law hJ hc hi he
  have ha : Site f (√J) 0 := ⟨hf,sqrt_nonneg _,h₁,h₂⟩
  have hh := site_scalar ha hg (hb _ _ ha) hR
  have hv := mul_le_mul_of_nonneg_left (hp F hs hF f _ ha he) (price_pos hg.level hR).le
  rw [h₄] at hh
  rw [show energyMean f = marginalMean F i (weight 0) from h₃] at hh
  unfold siteCost at hh
  unfold siteCost at hv
  rw [sq_sqrt hJ,h₃] at hh hv
  unfold charge coefficient price
  unfold price at hv
  linarith only [hh,hv]

end Static
end Late
end FengWangKac.Boltzmann
