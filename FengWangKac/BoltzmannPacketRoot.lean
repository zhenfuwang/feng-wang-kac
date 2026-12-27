import FengWangKac.BoltzmannPacketJets

/-! # The scaled square root in the thin velocity packet -/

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

theorem Jet.linear (N : ℕ) (L : Velocity →L[ℝ] E) : Jet N unitWeight (fun _ x => L x) := by
  have h : Grows unitWeight (fun _ x => ‖L x‖) := by
    refine ⟨‖L‖,norm_nonneg _,1,fun R hr x => ?_⟩
    rw [unitWeight,abs_one,mul_one,pow_one]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (by unfold size; linarith only [hr]) (norm_nonneg _))
  rcases N with _|N
  · exact Jet.zero h
  refine Jet.succ h ?_
  convert Jet.const N L using 1
  funext R x
  exact L.fderiv

theorem Jet.scale_square (N : ℕ) : Jet N unitWeight (fun R _ => R^2) := by
  refine Jet.constant N (g := fun R : ℝ => R^2) ?_
  refine ⟨1,one_pos.le,2,fun R hr x => ?_⟩
  dsimp only
  rw [unitWeight,abs_one,mul_one,one_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hr (by unfold size; linarith only [norm_nonneg x]) _

def root (R : ℝ) (x : Velocity) := √(1+R^2*‖x‖^2)
def damp (R : ℝ) (x : Velocity) := (root R x)⁻¹

theorem root_one (R : ℝ) (x : Velocity) : 1 ≤ root R x :=
  le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg ‖x‖)])

theorem root_pos (R : ℝ) (x : Velocity) : 0 < root R x := one_pos.trans_le (root_one _ _)

theorem root_size (R : ℝ) (x : Velocity) : R*‖x‖ ≤ root R x :=
  le_sqrt_of_sq_le (by rw [mul_pow]; linarith)

theorem damp_pos (R : ℝ) (x : Velocity) : 0 < damp R x := inv_pos.mpr (root_pos _ _)

theorem damp_le (R : ℝ) (x : Velocity) : damp R x ≤ 1 :=
  inv_le_one_of_one_le₀ (root_one _ _)

theorem damp_size (R : ℝ) (x : Velocity) : damp R x * (R*‖x‖) ≤ 1 := by
  rw [damp,inv_mul_le_iff₀ (root_pos _ _),mul_one]
  exact root_size _ _

theorem root_smooth (R : ℝ) : ContDiff ℝ ∞ (root R) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ)))).sqrt (by intro; dsimp; positivity)

theorem damp_smooth (R : ℝ) : ContDiff ℝ ∞ (damp R) :=
  (root_smooth R).inv (fun x => (root_pos R x).ne')

theorem norm_squared_deriv (x : Velocity) :
    HasFDerivAt (fun y : Velocity => ‖y‖^2) ((2:ℝ) • innerSL ℝ x) x := by
  simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt

theorem root_deriv (R : ℝ) (x : Velocity) :
    HasFDerivAt (root R) ((R^2 * damp R x) • innerSL ℝ x) x := by
  have h := (((norm_squared_deriv x).const_mul (R^2)).const_add 1).sqrt (by dsimp; positivity)
  convert h using 1
  ext y
  simp [damp,root,div_eq_mul_inv]
  ring

end Packets

end FengWangKac.Boltzmann
