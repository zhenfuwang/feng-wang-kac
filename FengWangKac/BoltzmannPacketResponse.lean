import FengWangKac.BoltzmannPacketTriple

/-! # Bounding one-step responses to transverse tests by angular hit probabilities -/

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

structure Response (G : Pair → ℝ) (R γ : ℝ) (b : Angular) (H : Set Velocity) : Prop where
  measurable : Measurable G
  nonneg : ∀ p, 0 ≤ G p
  symmetric : ∀ p, G p.swap = G p
  high : H ⊆ separated (7*R/10)
  bound : ∀ s ∈ locations R, ∀ t ∈ locations R, ∀ v w : Velocity, Near R s v → Near R t w →
    G (v,w) ≤ speed (v,w)^γ * (rays b (incoming (v,w))).real (hits (v,w) H)

namespace Response

variable (hG : Response G₁ R γ b H₁)
include hG

theorem positive_hit (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hg : 0 < G₁ (v,w)) :
    ∃ σ : Direction, (outgoing (v,w) σ).1 ∈ H₁ ∨ (outgoing (v,w) σ).2 ∈ H₁ := by
  have hG₀ := hg.trans_le (hG.bound _ hs _ ht v w hv hw)
  by_contra! hu
  have hn : hits (v,w) H₁ = ∅ :=
    Set.eq_empty_of_forall_notMem fun σ hx => hx.2.elim (hu σ).1 (hu σ).2
  rw [hn,measureReal_empty,mul_zero] at hG₀
  exact lt_irrefl _ hG₀

theorem selection (hr : 0 < R) (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hg : 0 < G₁ (v,w)) :
    speed (v,w) ∈ Icc R (3*R) ∧
      (s ∈ segment R ∧ t = -R ∨ s = -R ∧ t ∈ segment R) := by
  obtain ⟨σ,hGσ⟩ := hG.positive_hit hs ht hv hw hg
  exact reach_select hr hs ht hv hw (σ := σ) (hGσ.imp (fun hG₁ => hG.high hG₁) (fun hG₂ => hG.high hG₂))

theorem vanishes (hr : 0 < R) (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hd : |s-t| ≤ R) : G₁ (v,w) = 0 := by
  refine le_antisymm (le_of_not_gt fun hg => ?_) (hG.nonneg _)
  obtain ⟨σ,hGσ⟩ := hG.positive_hit hs ht hv hw hg
  have hu := reach_speed hv hw (σ := σ) (hGσ.imp (fun hG₁ => hG.high hG₁) (fun hG₂ => hG.high hG₂))
  linarith only [hu,hr,hd,(abs_le.mp (near_speed hv hw)).2]

theorem estimate (hr : 0 < R) (hGγ : γ ≤ 0)
    (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hC : 0 ≤ C)
    (he : R ≤ speed (v,w) → rays b (incoming (v,w)) (hits (v,w) H₁) ≤ ENNReal.ofReal C) :
    G₁ (v,w) ≤ R^γ * C := by
  by_cases hg : 0 < G₁ (v,w)
  · have hx := (hG.selection hr hs ht hv hw hg).1.1
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he hx)
    rw [ENNReal.toReal_ofReal hC] at hu
    exact (hG.bound _ hs _ ht _ _ hv hw).trans
      (mul_le_mul (Real.rpow_le_rpow_of_nonpos hr hx hGγ) hu measureReal_nonneg (by positivity))
  exact (not_lt.mp hg).trans (by positivity)

end Response

end Packets

end FengWangKac.Boltzmann
