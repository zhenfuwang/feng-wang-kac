import FengWangKac.BoltzmannLocalPartReplace

/-! # The dissipative statistic after a local replacement -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem replacement_upper (hg : PositiveDensity g) (hd : δ ≤ r) (hquad :
    ∀ p, speed p ≤ δ → Dissipative.coefficient W (slow g δ) g p ≤ L) (p : Pair) :
    Dissipative.coefficient W (slow g δ) g p ≤
      replacement W g r δ L p + Boltzmann.excess (W.far r) g p := by
  rw [replace_eq,far]
  rcases le_or_gt (speed p) δ with hp|hp
  · rw [if_pos hp,if_neg (not_lt.mpr (hp.trans hd)),add_zero]
    exact hquad p hp
  rw [if_neg hp.not_ge,linear_outside hg W hp,near]
  rcases le_or_gt (speed p) r with h|h
  · rw [if_pos h,if_neg h.not_gt,add_zero]
  rw [if_neg h.not_ge,if_pos h,zero_add]

theorem compare (hg : PositiveDensity g) (hm : Measurable g) (hi : PairIntegrable W g)
    (hr : 0 < R) (hd : δ ≤ r) (hquad :
    ∀ p, speed p ≤ δ → Dissipative.coefficient W (slow g δ) g p ≤ L) :
    ∀ᵐ p ∂pairReference hg, adjusted W (slow g δ) g p ≤
      R * (localKernel W g r δ L R p - localProjection W g r R p.1 -
        localProjection W g r R p.2 + outside W g r R p) := by
  have hs := split_projection hg hm hi r
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with p h₁ h₂
  rw [adjusted,h₁,h₂,localKernel,localProjection,localProjection,outside,centered,
    ← mul_sub,← mul_sub,← mul_add,mul_inv_cancel_left₀ hr.ne']
  linarith only [replacement_upper hg hd hquad p]

theorem split (hg : PositiveDensity g) (hm : Measurable g) (hi : PairIntegrable W g)
    (hn : 2 ≤ n) (hr : 0 < R) (hd : δ ≤ r)
    (hquad : ∀ p, speed p ≤ δ → Dissipative.coefficient W (slow g δ) g p ≤ L)
    (hp : Patch (hg.law : Measure Velocity) n a (localKernel W g r δ L R)
      (localProjection W g r R))
    (hsq : SquareAt (W.far r) g R)
    (ht : R * tailAt (W.far r) g R n ≤ A) :
    Separation.Split W g n a R A := by
  have he := centered_law (restricted hi hm (W.far_le r)) hg hm
  have ha : Away (hg.law : Measure Velocity) n R A (outside W g r R) :=
    ⟨scaled_center he R⁻¹,unit_second hg hr hsq,ht⟩
  exact hp.split hg ha hn hr.le (slow_charge hg hm δ) (compare hg hm hi hr hd hquad)

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
