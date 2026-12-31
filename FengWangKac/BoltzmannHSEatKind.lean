import FengWangKac.BoltzmannHSEatSetup

/-! # The positive and signed choices of a moving spatial probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

inductive Kind (r K : ℝ) : (Velocity → ℝ) → ℝ → Prop
  | single : Kind r K (cone r) 1
  | double (h : Velocity) (hh : ‖h‖ ≤ r) : Kind r K (gap r h) (8/K)

theorem Kind.probe (hk : Kind r K ψ J) (hr : 0 < r) : Probe r ψ := by
  cases hk with
  | single => exact probe_cone hr
  | double h hh => exact probe_gap hr hh

theorem Kind.nn (hk : Kind r K ψ J) (hK : 1 ≤ K) : 0 ≤ J := by cases hk <;> positivity

def mass (X : ℝ) (u : ℝ → Velocity → ℝ) (r : ℝ) :=
  maximum X (cone r) u

theorem Kind.below (hk : Kind r K ψ J) (hl : S.Limit φ u) (hr : 0 < r)
    (hX : 1 ≤ X) (ha : 0 ≤ a) :
    maximum X ψ u a ≤ mass X u r a := by
  cases hk with
  | single => exact le_rfl
  | double h hh => exact maximum_gap hl hr hh hX ha

theorem Kind.drift (hk : Kind r K ψ J)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P) (hc : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 < κ₀) (hF : Floor f X κ₀)
    (hx : Top X ψ f x) (hη : 0 < η)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X ψ f x + damping l ν₀ K κ₀ * tapered X ψ f x ≤
      price γ ν₀ X B G L A η r P f * Z + source G B * r^(3+ν₀)*P +
        excursion G ν₀ K κ₀ * J * tapered X (cone (8*K*r)) f x := by
  cases hk with
  | single =>
    rw [mul_one]
    exact cone_drift hb hg hγ hf hc hs hκ hF hx hη hi
  | double h hh => exact gap_drift hb hg hγ hf hc hs hκ hF hh hx hη hi

theorem near_nn (hL : 1 ≤ L) (hG : 1 ≤ G) : 0 ≤ near_cost L G := by
  unfold near_cost
  positivity

theorem influence_nn (hs : Separation K A L r) (hη : 0 < η) (hB : 1 ≤ B)
    (hG : 1 ≤ G) (ν₀ : ℝ) : 0 ≤ influence ν₀ B G L A η r := by
  have h₁ := near_nn hs.long hG
  exact add_nonneg (by positivity) (farCost_nn hs.mid hs.long hG hB _ _)

theorem localizedCost_nn (hL : 1 ≤ L) (hη : 0 < η) (hG : 1 ≤ G) (γ ν₀ : ℝ) :
    0 ≤ localizedCost γ ν₀ G L η := by
  have h₁ := near_nn hL hG
  unfold localizedCost
  positivity

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
