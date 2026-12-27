import FengWangKac.BoltzmannPacketTaylorTest

/-! # Packet probes from a density remainder in total variation -/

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
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

open Tilt

theorem Cover.first_probe (hc : Cover ψ H₁ H₂ (B*R^2)) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hg : PositiveDensity g)
    (hr : 1 ≤ R) (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : MeasurableSet H₁) (h₂ : MeasurableSet H₂) (hh : H₂ ⊆ separated (7*R/10))
    (hi : (velocityLaw f).real H₂ ≤ tiny R)
    (he : Expected volume (firstError b γ f g t) (M*t^2))
    (hrw : B*rowCost b γ C ≤ D) (hm : 0 ≤ M) (hd : M ≤ D) :
    Probe (velocityLaw f) (velocityLaw g) b γ R t D H₁ H₂ := by
  haveI := velocityLaw_prob hf.density
  haveI := velocityLaw_prob hg
  have hμ := (log_bounded hf).capped
  have hV := variation_rows hμ hb.folded hγ hc.two hc.curvature
  have hs := hV.above (show B*R^2*rowCost b γ C ≤ D*R^2 by
    linarith only [mul_le_mul_of_nonneg_right hrw (sq_nonneg R)])
  refine ⟨_,variation_response hb (zero_lt_one.trans_le hr) hh h₂
    hc.toUnitTest hc.two hc.curvature γ,hs,?_⟩
  have hu := (abs_le.mp (hc.first_moment hf hb.folded hγ hg he)).2
  have hx : meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f) ≤
      meanPair (above (variation b γ ψ)) (velocityLaw f) (velocityLaw f) :=
    integral_mono hV.integrable hs.integrable (fun _ => le_max_left _ _)
  have ht₀ := ht.1
  have ht₁ : t ≤ √t := le_sqrt_of_sq_le (by nlinarith [ht.2])
  have hd' := hm.trans hd
  have hcost : M ≤ D * R^2 := hd.trans
    (le_mul_of_one_le_right hd' (one_le_pow₀ hr))
  unfold errorCost
  linarith only [hc.minor (μ := velocityLaw g) h₁,(hc.major h₂).trans hi,hu,
    mul_le_mul_of_nonneg_left hx ht₀,mul_le_mul_of_nonneg_right hcost (sq_nonneg t),
    mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ D*R^2*t by positivity)]

end Packets

end FengWangKac.Boltzmann
