import FengWangKac.BoltzmannPacketTubeGain

/-! # A lower bound for gain on the outgoing tube throughout the packet window -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

theorem close_mass (he : Close μ ν r) (hm : MeasurableSet H₁) :
    |μ.real H₁ - ν.real H₁| ≤ r := by
  simpa only [one_mul,mark_mean hm] using he _ 1 (mark_meas hm) (mark_norm _)

theorem intensity_packet (hγ : γ ≤ 0) (hr : 1 ≤ R) :
    intensity γ R ≤ packetMass R := by
  rw [intensity_eq,packetMass]
  exact (mul_le_of_le_one_right (exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos hr hγ)).trans (exp_le_exp.mpr (by nlinarith))

def tubeFactor (b : Angular) (γ α : ℝ) := (α/2)^2 * creation b γ

theorem tubeFactor_pos (hb : PowerAngles b β ν₀ (π/2) l D) (γ : ℝ) (hα : 0 < α) :
    0 < tubeFactor b γ α := mul_pos (by positivity) (creation_pos hb _)

theorem tube_gain (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hα : 0 < α) (hL : 0 ≤ L) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, ∀ μ f, AtScale μ R α M →
      PositiveDensity f → Close (velocityLaw f) μ (L*t) →
      tubeFactor b γ α * intensity γ R ≤
        ∫ p in tube R 6, averagedGain (largeRate b γ) f p := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    negligible hγ 0 L (by norm_num : (2:ℝ) < 12) (half_pos hα)] with R hr hl
  have hr' : 0 < R := by linarith
  have hp : 0 < α/2*packetMass R := mul_pos (half_pos hα) (packetMass_pos R)
  simp only [pow_zero,mul_one] at hl
  intro t ht μ f hs hf he
  have bound : L*t ≤ α/2 * packetMass R :=
    (mul_le_mul_of_nonneg_left ht.2 hL).trans (hl.trans
      (mul_le_mul_of_nonneg_left (intensity_packet hγ.nonpos (by linarith)) (half_pos hα).le))
  have lo (U : Set Velocity) (hm : MeasurableSet U) (hu : α*packetMass R ≤ μ.real U) :
      α/2*packetMass R ≤ (velocityLaw f).real U := by
    linarith [(abs_le.mp (close_mass he hm)).1]
  have hc := packet_large hb hγ.nonpos hr (by linarith : 1 < R/2)
  have h₁ := (first_open R).measurableSet
  have h₂ := (second_open R).measurableSet
  refine le_trans ?_ (opposite_gain (largeRate_bounded hb hγ) hf hc
    (tube_inside hr') (tube_open R 6).measurableSet h₁ h₂)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (lo _ h₁ hs.right) (lo _ h₂ hs.left) hp.le measureReal_nonneg) hc.positive)
  unfold tubeFactor intensity
  exact le_of_eq (by ring)

end Packets

end FengWangKac.Boltzmann
