import FengWangKac.BoltzmannRevealBlock

/-! # The revealed penalty on positive and zero-mass conditioning fibers -/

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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def sectionPenalty (W : Rate) (f g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (x : Configuration 1) :=
  revealedPenalty W f g₁ g₂ (onlyVelocity x) * f (onlyVelocity x)

theorem Profile.section_penalty_integral (h : Profile F hf g₁ g₂)
    (hw : W.pair.Bounded K) {hn : 2 ≤ n} (ht : TrialTerms W F f hn) (hm : Measurable f) :
    Integrable (sectionPenalty W f g₁ g₂) ∧
    (∫ x, sectionPenalty W f g₁ g₂ x) = nextPenalty W f g₁ g₂ := by
  have hi := (h.revealed_penalty hw ht hm).1
  exact ⟨onlyVelocity_preserving.integrable_comp_of_integrable hi,
    onlyVelocity_preserving.integral_comp' (fun w => revealedPenalty W f g₁ g₂ w * f w)⟩

theorem Profile.revealed_zero (h : Profile F hf g₁ g₂) (W : Rate) :
    ∀ᵐ w ∂volume, g₁ w = 0 → revealedPenalty W f g₁ g₂ w = 0 := by
  have hh : ∀ᵐ p : Pair ∂(volume : Measure Velocity).prod volume,
      g₁ p.1 * g₁ p.2 = 0 → g₂ p = 0 := (pairReference_ae hf).mp h.toTwoLabels.zeros
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with w hw hz
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with v hv
  simp [revealedGap,rootGap,h.symm v w,hv (by simp [hz]),hz]

theorem sectionPenalty_eq {w : Velocity} (h : ∀ᵐ v ∂volume, g₂ (v,w) = g₁ w * g₁' v)
    (hp : 0 ≤ g₁ w) (W : Rate) (f : Velocity → ℝ) :
    revealedPenalty W f g₁ g₂ w = g₁ w * gainPenalty W f g₁' := by
  rw [gainPenalty,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with v hv
  rw [revealedGap,rootGap,hv,sqrt_mul hp,rootPenalty,
    show √(g₁ w)*√(g₁' v) - √(g₁ w) = √(g₁ w)*(√(g₁' v)-1) by ring,
    mul_pow,sq_sqrt hp,mul_assoc]

theorem Profile.section_penalty (h : Profile F hf g₁ g₂) (W : Rate)
    (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) (hm : 1 ≤ m₀) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, (leftMarginal J x = 0 → sectionPenalty W f g₁ g₂ x = 0) ∧
      (0 < leftMarginal J x → ∀ a b, Profile (conditional J x) hf a b →
        sectionPenalty W f g₁ g₂ x = leftMarginal J x * gainPenalty W f a) := by
  intro J
  filter_upwards [h.single_block e,h.revealed_ratio e hm,
    onlyVelocity_preserving.quasiMeasurePreserving.ae (h.revealed_zero W)] with x hx hy hz
  change leftMarginal J x = f (onlyVelocity x) * g₁ (onlyVelocity x) at hx
  constructor
  · intro he
    rw [sectionPenalty,hz ((mul_eq_zero.mp (hx.symm.trans he)).resolve_left
      (hf.pos _).ne'),zero_mul]
  intro hp a b ha
  rw [sectionPenalty,sectionPenalty_eq (hy hp a b ha) (h.na _) W f,hx]
  ring

end FengWangKac.Boltzmann
