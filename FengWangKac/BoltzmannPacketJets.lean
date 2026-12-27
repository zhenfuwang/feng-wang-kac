import FengWangKac.BoltzmannPacketPolynomial

/-! # Weighted polynomial control of all velocity derivatives up to a fixed order -/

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

def Jet (N : ℕ) (w : ℝ → Velocity → ℝ) (P : ℝ → Velocity → E) : Prop :=
  ∀ i ≤ N, Grows w (fun R x => ‖iteratedFDeriv ℝ i (P R) x‖)

namespace Jet

theorem value (hj : Jet N w₀ P₀) : Grows w₀ (fun R x => ‖P₀ R x‖) := by
  simpa only [norm_iteratedFDeriv_zero] using hj 0 (Nat.zero_le _)

theorem zero (h₀ : Grows w₀ (fun R x => ‖P₀ R x‖)) : Jet 0 w₀ P₀ := by
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]
  simpa only [norm_iteratedFDeriv_zero] using h₀

theorem succ (h₀ : Grows w₀ (fun R x => ‖P₀ R x‖))
    (hj : Jet N w₀ (fun R => fderiv ℝ (P₀ R))) : Jet (N+1) w₀ P₀ := by
  rintro (_|i) hi
  · simpa only [norm_iteratedFDeriv_zero] using h₀
  simpa only [norm_iteratedFDeriv_fderiv] using hj i (Nat.le_of_succ_le_succ hi)

theorem constant (N : ℕ) {g : ℝ → E} (hg : Grows unitWeight (fun R _ => ‖g R‖)) :
    Jet N unitWeight (fun R _ => g R) := by
  intro i _
  rcases i with _|i
  · simpa only [norm_iteratedFDeriv_zero] using hg
  simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using Grows.zero unitWeight

theorem const (N : ℕ) (x : E) : Jet N unitWeight (fun _ _ => x) := by
  apply constant
  exact ⟨‖x‖,norm_nonneg _,0,by simp [unitWeight]⟩

theorem smooth_order {F : Velocity → E} (h₀ : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ n F :=
  h₀.of_le (by exact_mod_cast (WithTop.coe_le_coe.mpr
    (show (n:ℕ∞) ≤ ⊤ from le_top) : ((n:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)))

theorem add (h₁ : Jet N w₀ P₀) (h₂ : Jet N w₀ P₃)
    (hP : ∀ R, ContDiff ℝ ∞ (P₀ R)) (hQ : ∀ R, ContDiff ℝ ∞ (P₃ R)) :
    Jet N w₀ (fun R x => P₀ R x + P₃ R x) := by
  intro i hi
  refine ((h₁ i hi).add (h₂ i hi)).mono ?_
  intro R _ x
  dsimp only
  rw [iteratedFDeriv_add_apply' (smooth_order (hP R) i).contDiffAt
    (smooth_order (hQ R) i).contDiffAt]
  exact norm_add_le _ _

theorem smul (h₁ : Jet N w₀ f₁) (h₂ : Jet N unitWeight P₀)
    (hf : ∀ R, ContDiff ℝ ∞ (f₁ R)) (hP : ∀ R, ContDiff ℝ ∞ (P₀ R)) :
    Jet N w₀ (fun R x => f₁ R x • P₀ R x) := by
  intro k hk
  let g := fun i R x => (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f₁ R) x‖ *
    ‖iteratedFDeriv ℝ (k-i) (P₀ R) x‖
  have hg (i : ℕ) (hi : i ∈ Finset.range (k+1)) : Grows w₀ (g i) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((h₁ i (hi'.trans hk)).scale_by (Nat.cast_nonneg (k.choose i))).mul
      (h₂ (k-i) ((Nat.sub_le k i).trans hk)) (fun _ _ => norm_nonneg _)
  refine (Grows.sum _ hg).mono ?_
  intro R _ x
  exact norm_iteratedFDeriv_smul_le (smooth_order (hf R) k) (smooth_order (hP R) k) x le_rfl

theorem mul (h₁ : Jet N w₀ f₁) (h₂ : Jet N unitWeight f₂)
    (hf : ∀ R, ContDiff ℝ ∞ (f₁ R)) (hg : ∀ R, ContDiff ℝ ∞ (f₂ R)) :
    Jet N w₀ (fun R x => f₁ R x * f₂ R x) := h₁.smul h₂ hf hg

end Jet

end Packets

end FengWangKac.Boltzmann
