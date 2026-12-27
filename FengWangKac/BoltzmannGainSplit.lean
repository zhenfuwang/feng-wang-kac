import FengWangKac.BoltzmannLossEnvelope

/-! # Separating a bounded gain from the reflected equation -/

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
variable {rate source : ℝ → ℝ}

theorem LogSlice.density_balance (h : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (ha : Axial W) (p : Pair) :
    densityExcess W f p = averagedGain W f p - W.pair.frequency p * product f f p := by
  rw [densityExcess,angularExcess_eq h.density h.continuous ha (hw.integrable p),
    excess_product h.density,Jump.generator,Jump.frequency,← integral_mul_const]
  have hi := h.bounds.gain_integrable h.continuous.measurable hw p
  have hj := (hw.integrable p).mul_const (product f f p)
  change _ = (∫ σ, W (p,σ)*outgoingMass f (p,σ) ∂surface) - _
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with σ
  rw [Jump.move,Rate.pair_target,mul_sub]
  rfl

theorem LogSlice.density_split (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (U : EventCut) (p : Pair) :
    densityExcess W f p = densityExcess (U.keep W) f p + densityExcess (U.compl.keep W) f p := by
  have hi := h.density_integrable hb (W := U.keep W) (fun z => (U.le W z).trans (hw z)) p
  have hj := h.density_integrable hb (W := U.compl.keep W)
    (fun z => (U.compl.le W z).trans (hw z)) p
  simp only [densityExcess_eq]
  rw [← mul_add,← integral_add hi hj]
  congr 1
  apply integral_congr_ae
  filter_upwards with σ
  rw [← add_mul]
  have ht := U.partition W (p,σ)
  simp only [one_mul] at ht
  rw [ht]

theorem LogSlice.gain_control (h : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : b.Folded)
    (ht : (largePart (full b γ) τ).pair.Bounded K) (v w : Velocity) :
    averagedGain (largePart (full b γ) τ) f (v,w) ≤
      densityExcess (full b γ) f (v,w) + f v*(lossScale L C a b.betaTwo*linearEnergy v)*
        fluxEnvelope (a/2) v w + (K*f v)*f w := by
  let U := smallDeflection τ
  let W := full b γ
  let J := U.compl.keep W
  have he : densityExcess W f (v,w) = densityExcess (U.keep W) f (v,w) +
      densityExcess J f (v,w) := h.density_split hb (fun _ => le_rfl) U _
  have ha : Axial J := U.compl.axial (full_axial b γ)
  have hw : J.pair.Bounded K := ht
  have hl := h.loss_bound hγ hb (U.le W) v w
  have hf := mul_le_mul_of_nonneg_right (hw.bound (v,w)) (product_pos h.density (v,w)).le
  rw [h.density_balance hw ha] at he
  change averagedGain J f (v,w) ≤ densityExcess W f (v,w) + _ + _
  simp only [product] at he hf
  linarith only [he,hf,hl]

end FengWangKac.Boltzmann
