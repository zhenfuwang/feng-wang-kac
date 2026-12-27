import FengWangKac.BoltzmannPairEnvelope
import FengWangKac.BoltzmannPovzner

/-! # Second derivative control for the symmetrized weak collision test -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

open Metric

/-- The bound here only involves the Hessian. This dependence makes the
error quadratic in the frequency for the Fourier tests. -/
def Curvature (ψ : Velocity → ℝ) (A : ℝ) :=
  ∀ v, ‖fderiv ℝ (fderiv ℝ ψ) v‖ ≤ A

theorem Curvature.first (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ) (v w : Velocity) :
    ‖fderiv ℝ ψ v - fderiv ℝ ψ w‖ ≤ A*‖v-w‖ := by
  have he := (hd.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => he z) (fun z _ => h z) (mem_univ w) (mem_univ v)

theorem Curvature.remainder (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (v z : Velocity) : |ψ (v+z)-ψ v-fderiv ℝ ψ v z| ≤ A*‖z‖^2 := by
  have hA := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) v)).trans (h v)
  have hb (w : Velocity) (hw : w ∈ closedBall v ‖z‖) :
      ‖fderiv ℝ ψ w - fderiv ℝ ψ v‖ ≤ A*‖z‖ := by
    refine (h.first hd w v).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rwa [← dist_eq_norm,← mem_closedBall]
  have ht := (convex_closedBall v ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hd.differentiable (by norm_num) w) hb (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : v+z ∈ closedBall v ‖z‖)
  rwa [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at ht

def weakFlux (ψ : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  pairSum ψ (outgoing p σ) - pairSum ψ p

theorem Curvature.weakFlux (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (p : Pair) (σ : Direction) :
    |Boltzmann.weakFlux ψ p σ -
      (fderiv ℝ ψ p.1 - fderiv ℝ ψ p.2) (shift p σ)| ≤ 2*A*‖shift p σ‖^2 := by
  have h₁ := abs_le.mp (h.remainder hd p.1 (shift p σ))
  have h₂ := h.remainder hd p.2 (-shift p σ)
  rw [map_neg,norm_neg] at h₂
  rw [Boltzmann.weakFlux,outgoing_shift,pairSum,pairSum,ContinuousLinearMap.sub_apply]
  dsimp only
  rw [sub_eq_add_neg p.2]
  have hh := abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,hh.1,hh.2]

theorem Curvature.mirror (h : Curvature ψ A) (hd : ContDiff ℝ 2 ψ)
    (p : Pair) (σ : Direction) :
    |mirrorSum (pairSum ψ) p σ| ≤ 3*A*speed p^2*(1-dot (incoming p) σ) := by
  let ω := Boltzmann.mirror (incoming p) σ
  have h₁ := h.weakFlux hd p σ
  have h₂ := h.weakFlux hd p ω
  have hl := ((fderiv ℝ ψ p.1 - fderiv ℝ ψ p.2).le_opNorm (shift p σ+shift p ω)).trans
    (mul_le_mul_of_nonneg_right (h.first hd _ _) (norm_nonneg _))
  change _ ≤ A*speed p*‖shift p σ + shift p (Boltzmann.mirror (incoming p) σ)‖ at hl
  rw [map_add,Real.norm_eq_abs,shift_sum_norm] at hl
  rw [shift_square] at h₁ h₂
  unfold ω at h₂
  rw [dot_mirror] at h₂
  change |Boltzmann.weakFlux ψ p σ + Boltzmann.weakFlux ψ p (Boltzmann.mirror (incoming p) σ)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

end FengWangKac.Boltzmann
