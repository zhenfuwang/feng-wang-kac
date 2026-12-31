import FengWangKac.BoltzmannHSLqFatou

/-! # Weak lower semicontinuity on two incoming and two outgoing legs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



variable {a b c d : Ω → ℝ} {A B C D : ℕ → Ω → ℝ} {K : ℝ≥0∞}
variable {X Y : Ω → Velocity} {Xs Ys : ℕ → Ω → Velocity}

def four (a b c d : Ω → ℝ) (V W X Y : Ω → Velocity) :=
  a • V + b • W - (c • X + d • Y)

theorem four_lower (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (ha : Varying μ A a) (hb : Varying μ B b) (hc : Varying μ C c) (hd : Varying μ D d)
    (hV : Weak μ 𝒰 Vs V) (hW : Weak μ 𝒰 Ws W)
    (hX : Weak μ 𝒰 Xs X) (hY : Weak μ 𝒰 Ys Y)
    (hk : ∀ᶠ n in (𝒰 : Filter ℕ),
      squareIntegral μ (four (A n) (B n) (C n) (D n) (Vs n) (Ws n) (Xs n) (Ys n)) ≤ K) :
    squareIntegral μ (four a b c d V W X Y) ≤ K := by
  have hz := (ha.abs.add hb.abs).add (hc.abs.add hd.abs)
  have h₁ := hV.reduce_scale hu ha hz (fun _ _ =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))) (fun _ =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have h₂ := hW.reduce_scale hu hb hz (fun _ _ =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))) (fun _ =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have h₃ := hX.reduce_scale hu hc hz (fun _ _ =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))) (fun _ =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have h₄ := hY.reduce_scale hu hd hz (fun _ _ =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))) (fun _ =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  exact ((h₁.add h₂).sub (h₃.add h₄)).lower hk

end Continuation.Viscosity
end FengWangKac.Boltzmann
