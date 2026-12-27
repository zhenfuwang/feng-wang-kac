import FengWangKac.BoltzmannPacketRoot

/-! # Differentiating the reciprocal square root without losing control at its center -/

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

theorem damp_deriv (R : ℝ) (x : Velocity) :
    HasFDerivAt (damp R) ((-(R^2) * damp R x ^ 3) • innerSL ℝ x) x := by
  have hd := (hasDerivAt_inv (root_pos R x).ne').comp_hasFDerivAt x (root_deriv R x)
  convert hd using 1
  ext y
  simp [damp]
  ring

theorem Jet.neg (hj : Jet N unitWeight f₁) (hf : ∀ R, ContDiff ℝ ∞ (f₁ R)) :
    Jet N unitWeight (fun R x => -f₁ R x) := by
  simpa only [neg_one_mul] using (Jet.const N (-1:ℝ)).mul hj (fun _ => contDiff_const) hf

theorem Jet.cube (hj : Jet N unitWeight f₁) (hf : ∀ R, ContDiff ℝ ∞ (f₁ R)) :
    Jet N unitWeight (fun R x => f₁ R x ^ 3) := by
  have h₂ := hj.mul hj hf hf
  simpa only [pow_succ,pow_zero,one_mul] using h₂.mul hj (fun R => (hf R).mul (hf R)) hf

theorem damp_jet (N : ℕ) : Jet N unitWeight damp := by
  have hv : Grows unitWeight (fun R x => ‖damp R x‖) := by
    refine (Grows.self unitWeight).mono ?_
    intro R _ x
    change ‖damp R x‖ ≤ |(1:ℝ)|
    rw [abs_one,Real.norm_of_nonneg (damp_pos R x).le]
    exact damp_le R x
  induction N with
  | zero => exact Jet.zero hv
  | succ N ih =>
    refine Jet.succ hv ?_
    have he : (fun R => fderiv ℝ (damp R)) =
        (fun R x => (-(R^2)*damp R x ^ 3) • innerSL ℝ x) :=
      funext fun R => funext fun x => (damp_deriv R x).fderiv
    rw [he]
    have h₁ := (Jet.scale_square N).neg (fun _ => contDiff_const)
    have h₂ := ih.cube damp_smooth
    have h₃ := h₁.mul h₂ (fun _ => contDiff_const) (fun R => (damp_smooth R).pow 3)
    exact h₃.smul (Jet.linear N (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ))
      (fun R => contDiff_const.mul ((damp_smooth R).pow 3)) (fun _ => (innerSL ℝ).contDiff)

end Packets

end FengWangKac.Boltzmann
