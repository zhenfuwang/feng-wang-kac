import FengWangKac.BoltzmannPacketDilation

/-! # Upper envelopes for the density of a packet offset -/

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
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

def offsetDensity (B ε R : ℝ) (v : Velocity) := ε * (siteWeight R * shape B R v)

def offset (B ε R : ℝ) := velocityLaw (offsetDensity B ε R)

theorem offset_meas (B ε R : ℝ) : Measurable (offsetDensity B ε R) :=
  measurable_const.mul (measurable_const.mul (shape_smooth B R).continuous.measurable)

theorem offset_pos (hε : 0 < ε) (hR : 0 < R) (B : ℝ) (v : Velocity) :
    0 < offsetDensity B ε R v := mul_pos hε (mul_pos (siteWeight_pos hR) (exp_pos _))

theorem offset_bound (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R)
    (hd : 0 ≤ D) (hv : D ≤ ‖v‖) :
    offsetDensity B ε R v ≤ ε*packetMass R*exp (-B*D^2)*dilate R (radialExp 0) v := by
  rw [offsetDensity,siteWeight,dilate,radialExp,pow_zero,one_mul,norm_smul,
    Real.norm_of_nonneg hR.le]
  have h : shape B R v ≤ exp (-B*D^2)*exp (-(R*‖v‖)) := by
    rw [shape,← exp_add,exp_le_exp]
    linarith only [root_size R v,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hv 2) hB]
  have := packetMass_pos R
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    hε.le).trans_eq ?_
  ring

theorem offset_majorant (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) (v : Velocity) :
    offsetDensity B ε R v ≤ ε*packetMass R*dilate R (radialExp 0) v := by
  simpa using offset_bound hB hε hR le_rfl (norm_nonneg v)

theorem offset_mass_expected (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    Expected volume (offsetDensity B ε R) (ε*packetMass R*radialMass 0) :=
  ((radial_expected hR 0).scale (mul_pos hε (packetMass_pos R)).le).mono (offset_meas B ε R)
    (fun v => (offset_pos hε hR B v).le) (offset_majorant hB hε hR)

theorem offset_first_expected (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    Expected volume (fun v => ‖v‖*offsetDensity B ε R v) (ε*packetMass R/R*radialMass 1) := by
  have hp := packetMass_pos R
  refine ((radial_expected hR 1).scale (by positivity : 0 ≤ ε*packetMass R/R)).mono
    (measurable_id.norm.mul (offset_meas B ε R)) (fun v => mul_nonneg (norm_nonneg _)
      (offset_pos hε hR B v).le) (fun v => ?_)
  refine (mul_le_mul_of_nonneg_left (offset_majorant hB hε hR v) (norm_nonneg _)).trans_eq ?_
  simp only [dilate,radialExp,pow_zero,one_mul,pow_one,norm_smul,Real.norm_of_nonneg hR.le]
  field_simp

end Packets

end FengWangKac.Boltzmann
