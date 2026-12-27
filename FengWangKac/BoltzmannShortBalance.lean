import FengWangKac.BoltzmannDriftIntegral

/-! # Closing the coupled inequalities for the entropy, its loss and the velocity moment -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def momentAverage (γ : ℝ) (F : Configuration n → ℝ) :=
  expectation F (sampleMean (softMoment γ))

def shortExponent (L B : ℝ) := 4*(36*L^2*B) + 2048*B

theorem shortExponent_nonneg (L : ℝ) (hB : 0 ≤ B) : 0 ≤ shortExponent L B := by
  unfold shortExponent
  positivity

theorem momentAverage_nonneg (γ : ℝ) (h : ∀ᵐ V ∂volume, 0 ≤ F V) :
    0 ≤ momentAverage γ F := by
  apply integral_nonneg_of_ae
  filter_upwards [h] with V hv
  exact mul_nonneg hv (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => (softMoment_pos _ _).le))

namespace SectorLaw

theorem short_balance (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ) (hb : b.Folded)
    (hd : ∀ z, W z ≤ full b γ z) (hf : LogSlice f c C a A L) (ht : 0 ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let I := ∫ r in (0:ℝ)..t, momentAverage γ (X r)
    let H := fun y : State n => normalizedEntropy y (tensorDensity f)
    let D := ∫ r in (0:ℝ)..t, entropyLoss W (X r)
    2 * H (X t) + D ≤ 2 * H x + 4*(36*L^2*b.betaTwo)*I ∧
      momentAverage γ (X t) ≤ momentAverage γ x + 2*H x + shortExponent L b.betaTwo * I := by
  intro X I H D
  have h₁ := hx.additive_drift hs hn hw hγ (SectorObservable.initial hs hf)
    (hf.carre_initial hn hγ hb hd) ht (-2)
  have h₂ := hx.additive_drift hs hn hw hγ (SectorObservable.moment hs hγ)
    (carre_moment hn hγ hb hd) ht 1
  have he := (hx.thermal_balance hs hn hw ht).2.1
  have hz := hx.flow hs hn hw ht
  have hp := hz.entropy hs hf.density hf.bounds
  have h₃ := entropy_difference hf.density (hx.entropy hs hf.density hf.bounds)
    (hx.entropy hs baseThermal_density baseThermal_bounds)
  have h₄ := entropy_difference hf.density hp (hz.entropy hs baseThermal_density baseThermal_bounds)
  change (-2) * (_ - _) ≤ D + (-2:ℝ)^2 * (36*L^2*b.betaTwo * I) at h₁
  change 1 * (momentAverage γ (X t) - momentAverage γ x) ≤
    D + (1:ℝ)^2 * (2048*b.betaTwo * I) at h₂
  have hu : 2 * H (X t) + D ≤ 2 * H x + 4*(36*L^2*b.betaTwo)*I := by
    unfold H X D
    linarith only [h₁,he,h₃,h₄]
  refine ⟨hu,?_⟩
  have hh : 0 ≤ H (X t) := hp.entropy_nonneg
  unfold shortExponent
  linarith only [hu,h₂,hh]

end SectorLaw

end FengWangKac.Boltzmann
