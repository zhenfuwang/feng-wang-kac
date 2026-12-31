import FengWangKac.BoltzmannLocalPartCenter

/-! # Converting a local replacement into two centered terms and a bounded drift -/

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

structure Away (μ : Measure Velocity) (n : ℕ) (R A : ℝ) (K₁ : Pair → ℝ) : Prop where
  centered : Centered μ K₁
  moment : Expected (μ.prod μ) (fun p => K₁ p ^ 2) 1
  tail : R * Sample.pairTail μ n K₁ ≤ A

theorem Patch.components [IsProbabilityMeasure μ] (hp : Patch μ n a K₀ q₀)
    (hf : Away μ n R A K₁) (hn : 2 ≤ n) (hr : 0 ≤ R)
    (hu : ∀ᵐ p ∂μ.prod μ, G₀ p ≤ R * (K₀ p - q₀ p.1 - q₀ p.2 + K₁ p)) :
    Components μ n a R A G₀ (Rosenthal.center μ K₀) K₁ (bias μ K₀ q₀) := by
  have hc : Centered μ (Rosenthal.center μ K₀) :=
    ⟨(center_test hp.test μ).meas,center_symm hp.symmetric μ,ae_of_all _ (center_zero hp.test μ)⟩
  refine ⟨hc,center_moment hp.test hp.moment,hp.growth,hf.centered,hf.moment,hf.tail,
    hp.drift (by omega),?_⟩
  filter_upwards [hu] with p h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hr)
  unfold Rosenthal.center bias
  linarith only [hp.mean.1]

theorem Patch.split (hg : PositiveDensity g)
    (hp : Patch (hg.law : Measure Velocity) n a K₀ q₀)
    (hf : Away (hg.law : Measure Velocity) n R A K₁)
    (hn : 2 ≤ n) (hr : 0 ≤ R) (hd : Charge g D₀)
    (hu : ∀ᵐ p ∂(hg.law : Measure Velocity).prod (hg.law : Measure Velocity),
      adjusted W D₀ g p ≤ R * (K₀ p - q₀ p.1 - q₀ p.2 + K₁ p)) :
    Separation.Split W g n a R A :=
  ⟨D₀,_,K₁,_,hg,hd,hp.components hf hn hr hu⟩

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
