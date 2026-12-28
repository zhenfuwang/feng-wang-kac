import FengWangKac.BoltzmannCoerciveDefectLimit
import FengWangKac.BoltzmannRelaxationClassification
import FengWangKac.BoltzmannRelaxationRotation

/-! # Continuity promotes the almost everywhere identity to every collision sphere -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

open Relaxation

theorem rotation_invariance (hc : Continuous h) (he : ∀ᵐ e ∂events, violation h e = 0)
    (U : Orthogonal) (p : Pair) : pairSum h p = pairSum h (turnPair U p) := by
  have ht : ∀ᵐ p : Pair ∂volume, ∀ᵐ σ ∂surface, violation h (p,σ) = 0 :=
    Measure.ae_ae_of_ae_prod he
  have hs : Continuous (pairSum h) := (hc.comp continuous_fst).add (hc.comp continuous_snd)
  have h₁ : pairSum h =ᵐ[volume] pairSum h ∘ turnPair U := by
    filter_upwards [ht,(turn_preserves U).quasiMeasurePreserving.ae ht] with q hq hq'
    haveI : NeZero surface := by
      refine ⟨fun h₀ => ?_⟩
      have hn : 0 < surface.real univ := by rw [surface_mass]; positivity
      simp [h₀] at hn
    obtain ⟨σ,ha,hb⟩ := (hq.and hq').exists
    simp only [violation,before,after,turn_outgoing,sub_eq_zero] at ha hb
    exact ha.trans hb.symm
  exact congrFun (Measure.eq_of_ae_eq h₁ hs (hs.comp (turn_continuous U))) p

theorem invariant (hc : Continuous h) (he : ∀ᵐ e ∂events, violation h e = 0) :
    Relaxation.Invariant h := by
  intro v w z y hm hn
  have h₀ : center (v,w) = center (z,y) := congrArg ((2:ℝ)⁻¹ • ·) hm
  obtain ⟨U,hU⟩ := choose_turn (v,w) (incoming (z,y))
  have hx := hU.trans (shell h₀ hn)
  have h₁ := rotation_invariance hc he U (v,w)
  rw [hx] at h₁
  exact h₁

end HardRelaxation

end FengWangKac.Boltzmann
