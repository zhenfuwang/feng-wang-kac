import FengWangKac.BoltzmannAngularEnergy

/-! # Marginal bounds on the excess and squared logarithmic changes -/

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

namespace LogSlice

theorem square_energy_bound (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    |squareGainLog W f p| ≤ 2*L^2*pairSize p * angularEnergy W p := by
  apply angularEnergy_control hb hw
  intro σ _
  rw [abs_of_nonneg (sq_nonneg _)]
  exact h.square_energy p σ

theorem square_speed_bound (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    |squareGainLog W f p| ≤ (3*L)^2/2*pairSize p^2*speed p^2 * angularEnergy W p := by
  apply angularEnergy_control hb hw
  intro σ _
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (h.square_speed p σ).trans_eq (by ring)

theorem gain_integrable (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    Integrable (fun σ => W (p,σ)*reflectedGain f p σ) surface := by
  let D := 2*L*√(pairSize p)*speed p
  have hm : AEStronglyMeasurable (fun σ => W (p,σ)*reflectedGain f p σ) surface :=
    ((W.measurable.mul (measurable_reflectedGain h.continuous.measurable)).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine ((angularEnergy_integrable hb hw p).const_mul (gainGrowth L D * pairSize p)).mono' hm ?_
  filter_upwards with σ
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (W.nonneg _)]
  have hl := h.logControl.nonneg
  have hd : 2*L*√(pairSize p)*‖shift p σ‖ ≤ D :=
    mul_le_mul_of_nonneg_left (shift_le_speed p σ) (by positivity)
  exact (mul_le_mul_of_nonneg_left (h.gain_mirror p σ hd) (W.nonneg _)).trans_eq (by ring)

theorem gain_bound (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair)
    (hD : ∀ σ, W (p,σ) ≠ 0 → 2*L*√(pairSize p)*‖shift p σ‖ ≤ D) :
    |angularExcess W f p| ≤ gainGrowth L D * pairSize p * angularEnergy W p := by
  rw [angularExcess,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/2| ≤ 1)).trans
    (angularEnergy_control hb hw fun σ hs => h.gain_mirror p σ (hD σ hs))

theorem gain_below (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    -(3*L*pairSize p * angularEnergy W p) ≤ angularExcess W f p := by
  have hi := (angularEnergy_integrable hb hw p).const_mul (-(3*L*pairSize p))
  have he := integral_mono hi (h.gain_integrable hb hw p) (fun σ =>
    (show -(3*L*pairSize p) * (W (p,σ)*(speed p^2*(1-dot (incoming p) σ))) ≤
        W (p,σ)*reflectedGain f p σ from
      le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (h.gain_lower p σ)
        (W.nonneg _))))
  rw [integral_const_mul,neg_mul] at he
  have hl := h.logControl.nonneg
  have hp := pairSize_pos p
  have hn := angularEnergy_nonneg W p
  have hu : 0 ≤ 3*L*pairSize p * angularEnergy W p := by positivity
  unfold angularExcess angularEnergy at *
  linarith only [hu,he]

end LogSlice

end FengWangKac.Boltzmann
