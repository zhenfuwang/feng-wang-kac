import FengWangKac.BoltzmannTransportCut

/-! # Pointwise comparison of large-change gains on an outward ball -/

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

theorem energy_components (hR : 0 ≤ R) (he : energy p ≤ R^2) :
    ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R := by
  unfold energy at he
  exact ⟨le_of_sq_le_sq (by linarith only [he,sq_nonneg ‖p.2‖]) hR,
    le_of_sq_le_sq (by linarith only [he,sq_nonneg ‖p.1‖]) hR⟩

theorem LogSlice.near_outgoing (h : LogSlice f c C a A L) (hR : 1 ≤ R)
    (he : energy p ≤ R^2) (hx : ‖(outgoing p' ω).1 - (outgoing p σ).1‖ ≤ 5*R⁻¹)
    (hy : ‖(outgoing p' ω).2 - (outgoing p σ).2‖ ≤ 5*R⁻¹) :
    outgoingMass f (p,σ) ≤ (exp (35*L))^2 * outgoingMass f (p',ω) := by
  have hh := energy_components (zero_le_one.trans hR) ((energy_outgoing p σ).trans_le he)
  have hu := h.near_density hR hh.1 hx
  have hv := h.near_density hR hh.2 hy
  exact (mul_le_mul hu hv (h.density.pos _).le ((h.density.pos _).le.trans hu)).trans_eq
    (by simp only [outgoingMass,after,product]; ring)

def nearFactor (γ L : ℝ) := (1+π)^(-γ)*(exp (35*L))^2

theorem nearFactor_pos (γ L : ℝ) : 0 < nearFactor γ L := by unfold nearFactor; positivity

theorem LogSlice.near_gain (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R)
    (he : energy (v,w) ≤ R^2) (hz : ‖z-w‖ ≤ R⁻¹) (hs : speed (v,w) ≤ speed (v,z))
    (ε : ℝ) :
    averagedGain (largeCut b γ ε) f (v,w) ≤
      nearFactor γ L * averagedGain (largeCut b γ ε) f (v,z) := by
  obtain ⟨U,hU,hu⟩ := near_collision v w z
  have hd : speed (v,z) ≤ speed (v,w)+1 := by
    have hh := norm_sub_le (v-w) (z-w)
    rw [show v-w-(z-w) = v-z by abel] at hh
    exact hh.trans (add_le_add le_rfl (hz.trans (inv_le_one_of_one_le₀ hR)))
  let W := largeCut b γ ε
  have hw := largeCut_bounded hb hγ ε
  have hi := h.bounds.gain_integrable h.continuous.measurable hw (v,w)
  have hj := h.bounds.gain_integrable h.continuous.measurable hw (v,z)
  let P (σ : Direction) := W ((v,z),σ)*outgoingMass f ((v,z),σ)
  have ht := turn_preserving U
  have hm : Integrable (P ∘ turn U) surface :=
    (ht.integrable_comp_emb (turn U).measurableEmbedding).mpr hj
  change _ ≤ _ * ∫ σ, P σ ∂surface
  rw [← ht.integral_comp' P,← integral_const_mul]
  refine integral_mono hi (hm.const_mul _) (fun σ => ?_)
  have hc : cosine (v,z) (turn U σ) = cosine (v,w) σ := dot_turn U hU σ
  have hh := transport_largeCut hγ.nonpos b ε hc hs hd
  have hp : 5*‖z-w‖ ≤ 5*R⁻¹ := by gcongr
  have hq := h.near_outgoing hR he ((hu σ).1.trans hp) ((hu σ).2.trans hp)
  have hf : 0 ≤ outgoingMass f ((v,w),σ) := (product_pos h.density _).le
  exact (mul_le_mul hh hq hf ((W.nonneg _).trans hh)).trans_eq (by
    simp only [P,W,nearFactor]
    ring)

end FengWangKac.Boltzmann
