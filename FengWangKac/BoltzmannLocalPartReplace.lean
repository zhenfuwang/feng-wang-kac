import FengWangKac.BoltzmannLocalPartSpeed

/-! # A constant majorant on the innermost relative speed ball -/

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

def band (W : Rate) (r δ : ℝ) := (W.near r).far δ

def replacement (W : Rate) (g : Velocity → ℝ) (r δ L : ℝ) (p : Pair) :=
  L * closePair δ p + Boltzmann.excess (band W r δ) g p

def localKernel (W : Rate) (g : Velocity → ℝ) (r δ L R : ℝ) (p : Pair) :=
  R⁻¹ * replacement W g r δ L p

def localProjection (W : Rate) (g : Velocity → ℝ) (r R : ℝ) (v : Velocity) :=
  R⁻¹ * projection (W.near r) g v

def outside (W : Rate) (g : Velocity → ℝ) (r R : ℝ) (p : Pair) :=
  R⁻¹ * centered (W.far r) g p

theorem local_meas (hg : PositiveDensity g) (hm : Measurable g) (W : Rate) (r δ L R : ℝ) :
    Measurable (localKernel W g r δ L R) :=
  measurable_const.mul ((measurable_const.mul (closePair_measurable δ)).add
    (measurable_excess hg hm _))

theorem local_symm (W : Rate) (g : Velocity → ℝ) (r δ L R : ℝ) (v w : Velocity) :
    localKernel W g r δ L R (v,w) = localKernel W g r δ L R (w,v) := by
  unfold localKernel replacement
  change R⁻¹ * (L*closePair δ (w,v).swap + Boltzmann.excess (band W r δ) g (w,v).swap) = _
  rw [closePair_swap,excess_swap]

theorem replace_eq (r δ : ℝ) (W : Rate) (g : Velocity → ℝ) (L : ℝ) (p : Pair) :
    replacement W g r δ L p =
      if speed p ≤ δ then L else Boltzmann.excess (W.near r) g p := by
  rcases le_or_gt (speed p) δ with hp|hp
  · simp [replacement,closePair,hp,band,far,not_lt.mpr hp]
  · simp [replacement,closePair,hp.not_ge,band,far,hp]

theorem close_test (δ : ℝ) : Rosenthal.Test (closePair δ) :=
  ⟨closePair_measurable δ,1,fun p => (abs_of_nonneg (closePair_range δ p).1).trans_le
    (closePair_range δ p).2⟩

theorem local_mean (hg : PositiveDensity g) (hm : Measurable g) (hi : PairIntegrable W g)
    (r δ L R : ℝ) :
    (∫ p, localKernel W g r δ L R p ∂pairReference hg) =
      R⁻¹ * (L * ∫ p, closePair δ p ∂pairReference hg) := by
  have hx : PairIntegrable (band W r δ) g :=
    restricted (restricted hi hm (W.near_le r)) hm ((W.near r).far_le δ)
  unfold localKernel replacement
  rw [integral_const_mul,integral_add (((close_test δ).integ (pairReference hg)).const_mul L)
    (excess_integrable hg hx),excess_mass hg hx,add_zero,integral_const_mul]

theorem local_zero (hg : PositiveDensity g) (hm : Measurable g) (hi : PairIntegrable W g)
    (r R : ℝ) :
    Integrable (localProjection W g r R) (Boltzmann.reference hg) ∧
    (∫ v, localProjection W g r R v ∂Boltzmann.reference hg) = 0 := by
  obtain ⟨ha,hb⟩ := zero hg (restricted hi hm (W.near_le r))
  refine ⟨ha.const_mul _,?_⟩
  unfold localProjection Boltzmann.reference
  rw [integral_const_mul,hb,mul_zero]

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
