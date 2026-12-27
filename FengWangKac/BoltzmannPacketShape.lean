import FengWangKac.BoltzmannPacketDamping

/-! # The unnormalized packet profile and all of its velocity derivatives -/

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

/-- Scale factors and mixing weights are placed in the measure on the parameters. -/
def shape (B R : ℝ) (x : Velocity) := exp (-(B*‖x‖^2 + root R x))
def slope (B R : ℝ) (x : Velocity) := -(2*B + R^2 * damp R x)
def scoreForm (B R : ℝ) (x : Velocity) := slope B R x • innerSL ℝ x

theorem shape_pos (B R : ℝ) (x : Velocity) : 0 < shape B R x := exp_pos _

theorem shape_upper (B R : ℝ) (x : Velocity) : shape B R x ≤ exp (-B*‖x‖^2) :=
  exp_le_exp.mpr (by linarith only [root_pos R x])

theorem shape_zero (B : ℝ) (x : Velocity) :
    shape B 0 x = exp (-1) * exp (-B*‖x‖^2) := by
  simp only [shape,root,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,add_zero,sqrt_one,← exp_add]
  congr 1
  ring

theorem shape_smooth (B R : ℝ) : ContDiff ℝ ∞ (shape B R) :=
  ((contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))).add (root_smooth R)).neg.exp

theorem slope_smooth (B R : ℝ) : ContDiff ℝ ∞ (slope B R) :=
  (contDiff_const.add (contDiff_const.mul (damp_smooth R))).neg

theorem score_smooth (B R : ℝ) : ContDiff ℝ ∞ (scoreForm B R) :=
  (slope_smooth B R).smul (innerSL ℝ).contDiff

theorem score_jet (N : ℕ) (B : ℝ) : Jet N unitWeight (scoreForm B) := by
  have h₁ := (Jet.scale_square N).mul (damp_jet N) (fun _ => contDiff_const) damp_smooth
  have h₂ := (Jet.const N (2*B)).add h₁ (fun _ => contDiff_const)
    (fun R => contDiff_const.mul (damp_smooth R))
  have h₃ : Jet N unitWeight (slope B) := h₂.neg
    (fun R => contDiff_const.add (contDiff_const.mul (damp_smooth R)))
  exact h₃.smul (Jet.linear N (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ))
    (slope_smooth B) (fun _ => (innerSL ℝ).contDiff)

theorem shape_deriv (B R : ℝ) (x : Velocity) :
    HasFDerivAt (shape B R) (shape B R x • scoreForm B R x) x := by
  have h := (((norm_squared_deriv x).const_mul B).add (root_deriv R x)).neg.exp
  convert h using 1
  ext y
  simp [shape,scoreForm,slope]
  ring

theorem shape_jet (N : ℕ) (B : ℝ) : Jet N (shape B) (shape B) := by
  have hv : Grows (shape B) (fun R x => ‖shape B R x‖) := Grows.self _
  induction N with
  | zero => exact Jet.zero hv
  | succ N ih =>
    refine Jet.succ hv ?_
    have he : (fun R => fderiv ℝ (shape B R)) =
        fun R x => shape B R x • scoreForm B R x :=
      funext fun R => funext fun x => (shape_deriv B R x).fderiv
    rw [he]
    exact ih.smul (score_jet _ _) (shape_smooth B) (score_smooth B)

end Packets

end FengWangKac.Boltzmann
